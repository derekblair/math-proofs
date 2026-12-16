import HasseOffsetSweep

/-! Filtering tuples of indices by a pairwise test. For a tuple `w` on a
stack the check counts in unary the pairs of positions `p < q` with
`w[q] = w[p]`, and again those with `rel w[q] w[p]`. Nothing is counted
exactly when the entries are distinct and no later entry is related to
an earlier one. The relation is computed by an oracle flow given only
through its specification, so the check does not depend on how the
relation is read from the input. -/
namespace HasseCounting.Stack.Odometer

/-! ### Counting violations -/

/-- The violations between a later entry `x` and an earlier entry `y`. -/
def ind (rel : ℕ → ℕ → Bool) (x y : ℕ) : ℕ :=
  (if x = y then 1 else 0) + (if rel x y then 1 else 0)

theorem ind_eq_zero (rel : ℕ → ℕ → Bool) (x y : ℕ) :
    ind rel x y = 0 ↔ x ≠ y ∧ rel x y = false := by
  unfold ind
  split_ifs <;> simp_all

theorem ind_le (rel : ℕ → ℕ → Bool) (x y : ℕ) : ind rel x y ≤ 2 := by
  unfold ind
  split_ifs <;> simp

/-- Violations met while the entries `rest` are processed after the reversed prefix `acc`. -/
def violations (rel : ℕ → ℕ → Bool) : List ℕ → List ℕ → ℕ
  | _, [] => 0
  | acc, x :: rest => (acc.map (ind rel x)).sum + violations rel (x :: acc) rest

theorem sum_ind_eq_zero (rel : ℕ → ℕ → Bool) (x : ℕ) (acc : List ℕ) :
    (acc.map (ind rel x)).sum = 0 ↔ ∀ y ∈ acc, x ≠ y ∧ rel x y = false := by
  simp [List.sum_eq_zero_iff,ind_eq_zero]

theorem sum_ind_le (rel : ℕ → ℕ → Bool) (x : ℕ) (acc : List ℕ) :
    (acc.map (ind rel x)).sum ≤ 2*acc.length := by
  induction acc with
  | nil => simp
  | cons y acc ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    have := ind_le rel x y
    omega

theorem violations_eq_zero (rel : ℕ → ℕ → Bool) (acc rest : List ℕ) :
    violations rel acc rest = 0 ↔ (∀ x ∈ rest, ∀ y ∈ acc, x ≠ y ∧ rel x y = false) ∧
      rest.Pairwise (fun y x => x ≠ y ∧ rel x y = false) := by
  induction rest generalizing acc with
  | nil => simp [violations]
  | cons x rest ih =>
    rw [violations,Nat.add_eq_zero_iff,sum_ind_eq_zero,ih,List.pairwise_cons]
    simp only [List.forall_mem_cons]
    constructor
    · rintro ⟨h1,h2,h3⟩
      exact ⟨⟨h1,fun x' hx' => (h2 x' hx').2⟩,fun x' hx' => (h2 x' hx').1,h3⟩
    · rintro ⟨⟨h1,h2⟩,h3,h4⟩
      exact ⟨h1,fun x' hx' => ⟨h3 x' hx',h2 x' hx'⟩,h4⟩

/-- No violation in a whole tuple: distinct entries, no later entry related to an earlier one. -/
theorem violations_nil (rel : ℕ → ℕ → Bool) (w : List ℕ) :
    violations rel [] w = 0 ↔ w.Pairwise (fun y x => x ≠ y ∧ rel x y = false) := by
  simp [violations_eq_zero]

theorem violations_le (rel : ℕ → ℕ → Bool) (acc rest : List ℕ) :
    violations rel acc rest ≤ 2*rest.length*(acc.length+rest.length) := by
  induction rest generalizing acc with
  | nil => simp [violations]
  | cons x rest ih =>
    have h1 := sum_ind_le rel x acc
    have h2 := ih (x :: acc)
    simp only [violations,List.length_cons] at h2 ⊢
    nlinarith

/-! ### Checking pairs on stacks -/

variable {K : Type} [DecidableEq K]

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

/-- A store property that writes to the listed stacks cannot disturb. -/
def Steady (regs : List K) (Ok : Store K → Prop) : Prop :=
  ∀ s A v, A ∈ regs → Ok s → Ok (s[A ↦ v])

/-- `Q` pushes `rel x y` on `R` when `X` holds `x` and `Y` holds `y`, for entries
below `dm`, in every store with `Ok`. -/
def Oracle (Q : Flow K) (X Y R : K) (rel : ℕ → ℕ → Bool) (Ok : Store K → Prop) (dm cq : ℕ) :
    Prop :=
  ∀ s x y, x < dm → y < dm → Ok s → s X = unary x → s Y = unary y →
    RunsLE Q s (s[R ↦ rel x y :: s R]) cq

theorem unary_append_unary (a b : ℕ) (l : List Bool) :
    unary a ++ (unary b ++ l) = unary (b + a) ++ l := by
  rw [← List.append_assoc,← unary_add,Nat.add_comm]

/-- Count a true bit popped from `R` on `Bad`. -/
def countBit (R Bad : K) : Flow K := guard R (put Bad true)

theorem countBit_runs {R Bad : K} (hRB : R ≠ Bad) (b : Bool) {s : Store K} {r : List Bool}
    (hR : s R = b :: r) :
    RunsLE (countBit R Bad) s (s[R ↦ r][Bad ↦ unary (if b then 1 else 0) ++ s Bad]) 2 := by
  cases b with
  | true =>
    have e : execute (popCode R) s = (some true,s[R ↦ r]) := by simp [popCode,execute,hR]
    refine (RunsLE.yes e ((put_runs Bad true _).le le_rfl)).congr rfl ?_ le_rfl
    simp [hRB.symm,unary_succ]
  | false =>
    have e : execute (popCode R) s = (some false,s[R ↦ r]) := by simp [popCode,execute,hR]
    refine (RunsLE.no e (Runs.nop.le le_rfl)).congr rfl ?_ (by omega)
    simp [hRB.symm]

/-- Compare the entry on `X` with the leading prefix entry on `P`, count the
violations on `Bad` and move the prefix entry to `P'`. -/
def visit (P P' X Y T X' Y' R Bad : K) (Q : Flow K) : Flow K :=
  .seq (peekRun P Y T) (.seq (cmpFlow X Y X' Y' R (· == .eq)) (.seq (countBit R Bad)
    (.seq Q (.seq (countBit R Bad) (.seq (dropAll Y) (transferRun P P' T))))))

theorem compare_eq_eq (a b : ℕ) : (compare a b == .eq) = decide (a = b) := by
  rcases lt_trichotomy a b with h | h | h
  · simp [Nat.compare_eq_lt.mpr h,h.ne]
  · simp [h]
  · simp [Nat.compare_eq_gt.mpr h,h.ne']

theorem visit_runs {P P' X Y T X' Y' R Bad : K} (h : [P,P',X,Y,T,X',Y',R,Bad].Nodup)
    {Q : Flow K} {rel : ℕ → ℕ → Bool} {Ok : Store K → Prop} {dm cq : ℕ}
    (hQ : Oracle Q X Y R rel Ok dm cq) (hS : Steady [P,P',X,Y,T,X',Y',R,Bad] Ok)
    (x y : ℕ) (hx : x < dm) (hy : y < dm) (acc : List ℕ) {s : Store K}
    (hP : s P = ulist (y :: acc)) (hX : s X = unary x)
    (hY : s Y = []) (hT : s T = []) (hX' : s X' = []) (hY' : s Y' = []) (hOk : Ok s) :
    RunsLE (visit P P' X Y T X' Y' R Bad Q) s
      (s[P ↦ ulist acc][P' ↦ unary y ++ false :: s P'][Bad ↦ unary (ind rel x y) ++ s Bad])
      (5*y+3*min x y+cq+14) := by
  nodup_ne h
  -- copy the prefix entry to `Y`
  have r1 := peekRun_runs (C := P) (X := Y) (T := T) (by assumption) (by assumption)
    (by assumption) (s := s) (a := y) (r := ulist acc) (by simpa using hP) hT
  rw [hY,List.append_nil] at r1
  let s1 := s[Y ↦ unary y]
  -- equality test
  have r2 := cmpFlow_runs (X := X) (Y := Y) (X' := X') (Y' := Y') (R := R)
    ⟨by assumption,by assumption,by assumption,by assumption,by assumption,by assumption,
      by assumption,by assumption,by assumption,by assumption⟩ (· == .eq) (x := x) (y := y)
    (s := s1) (by simp [s1, *]) (by simp [s1]) (by simp [s1, *]) (by simp [s1, *])
  rw [compare_eq_eq] at r2
  let s2 := s1[R ↦ decide (x = y) :: s1 R]
  have r3 := countBit_runs (R := R) (Bad := Bad) (by assumption) (decide (x = y)) (s := s2)
    (r := s R) (by simp [s2,s1, *])
  let s3 := s2[R ↦ s R][Bad ↦ unary (if decide (x = y) then 1 else 0) ++ s2 Bad]
  -- the oracle
  have ok3 : Ok s3 := hS _ _ _ (by simp) (hS _ _ _ (by simp) (hS _ _ _ (by simp)
    (hS _ _ _ (by simp) hOk)))
  have r4 := hQ s3 x y hx hy ok3 (by simp [s3,s2,s1, *]) (by simp [s3,s2,s1, *])
  let s4 := s3[R ↦ rel x y :: s3 R]
  have r5 := countBit_runs (R := R) (Bad := Bad) (by assumption) (rel x y) (s := s4)
    (r := s R) (by simp [s4,s3, *])
  let s5 := s4[R ↦ s R][Bad ↦ unary (if rel x y then 1 else 0) ++ s4 Bad]
  have r6 := dropAll_eq (A := Y) (unary y) (s := s5) (by simp [s5,s4,s3,s2,s1, *])
  let s6 := s5[Y ↦ []]
  have r7 := transferRun_runs (A := P) (B := P') (T := T) (by assumption) (by assumption)
    (by assumption) (s := s6) (a := y) (r := ulist acc) (by simp [s6,s5,s4,s3,s2,s1, *])
    (by simp [s6,s5,s4,s3,s2,s1, *])
  refine ((r1.le le_rfl).seq ((r2.le le_rfl).seq (r3.seq (r4.seq (r5.seq ((r6.le le_rfl).seq
    (r7.le le_rfl))))))).congr rfl ?_ ?_
  · funext k
    simp only [s6,s5,s4,s3,s2,s1,Function.update_apply]
    split_ifs <;> simp_all [ind,unary_append_unary]
  · simp only [length_unary]
    omega

theorem Steady.mono {regs regs' : List K} {Ok : Store K → Prop} (hs : ∀ A ∈ regs, A ∈ regs')
    (h : Steady regs' Ok) : Steady regs Ok :=
  fun s A v hA hOk => h s A v (hs A hA) hOk

theorem sum_map_le {l : List ℕ} {f : ℕ → ℕ} {c : ℕ} (h : ∀ a ∈ l, f a ≤ c) :
    (l.map f).sum ≤ l.length*c := by
  have := List.sum_le_length_nsmul (l.map f) c (fun x hx => by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact h a ha)
  rwa [List.length_map,smul_eq_mul] at this

/-- Check the entry on `X` against every entry of the prefix on `P`, restoring `P` through `P'`. -/
def scan (P P' X Y T X' Y' R Bad : K) (Q : Flow K) : Flow K :=
  .seq (.loop (peekCode P) (visit P P' X Y T X' Y' R Bad Q)) (transferAll P' P T)

theorem scanLoop_runs {P P' X Y T X' Y' R Bad : K} (h : [P,P',X,Y,T,X',Y',R,Bad].Nodup)
    {Q : Flow K} {rel : ℕ → ℕ → Bool} {Ok : Store K → Prop} {dm cq : ℕ}
    (hQ : Oracle Q X Y R rel Ok dm cq) (hS : Steady [P,P',X,Y,T,X',Y',R,Bad] Ok)
    (x : ℕ) (hx : x < dm) (acc : List ℕ) (hacc : ∀ y ∈ acc, y < dm) {s : Store K}
    (hP : s P = ulist acc) (hX : s X = unary x) (hY : s Y = []) (hT : s T = [])
    (hX' : s X' = []) (hY' : s Y' = []) (hOk : Ok s) :
    RunsLE (.loop (peekCode P) (visit P P' X Y T X' Y' R Bad Q)) s
      (s[P ↦ []][P' ↦ ulist acc.reverse ++ s P'][Bad ↦ unary ((acc.map (ind rel x)).sum) ++ s Bad])
      (acc.length*(8*dm+cq+15)+1) := by
  have h' := h
  nodup_ne h'
  induction acc generalizing s with
  | nil =>
    refine (RunsLE.exit (t := s) ?_).congr rfl ?_ (by simp)
    · simp [peekCode,execute,hP]
    · funext k
      simp only [Function.update_apply]
      split_ifs <;> simp_all
  | cons y acc ih =>
    have e : execute (peekCode P) s = (some true,s) := by
      cases y with
      | zero => simp [peekCode,execute,hP]
      | succ y => simp [peekCode,execute,hP,unary_succ]
    have v := visit_runs h hQ hS x y hx (hacc y (by simp)) acc hP hX hY hT hX' hY' hOk
    let s1 := s[P ↦ ulist acc][P' ↦ unary y ++ false :: s P'][Bad ↦ unary (ind rel x y) ++ s Bad]
    have g := ih (fun z hz => hacc z (by simp [hz])) (s := s1) (by simp [s1, *])
      (by simp [s1, *]) (by simp [s1, *]) (by simp [s1, *]) (by simp [s1, *]) (by simp [s1, *])
      (hS _ _ _ (by simp) (hS _ _ _ (by simp) (hS _ _ _ (by simp) hOk)))
    refine (RunsLE.again e v g).congr rfl ?_ ?_
    · funext k
      simp only [s1,Function.update_apply]
      split_ifs <;> simp_all [ulist_append,unary_append_unary]
    · have := hacc y (by simp)
      have := min_le_right x y
      simp only [List.length_cons,Nat.succ_mul]
      omega

theorem scan_runs {P P' X Y T X' Y' R Bad : K} (h : [P,P',X,Y,T,X',Y',R,Bad].Nodup)
    {Q : Flow K} {rel : ℕ → ℕ → Bool} {Ok : Store K → Prop} {dm cq : ℕ}
    (hQ : Oracle Q X Y R rel Ok dm cq) (hS : Steady [P,P',X,Y,T,X',Y',R,Bad] Ok)
    (x : ℕ) (hx : x < dm) (acc : List ℕ) (hacc : ∀ y ∈ acc, y < dm) {s : Store K}
    (hP : s P = ulist acc) (hP' : s P' = []) (hX : s X = unary x) (hY : s Y = [])
    (hT : s T = []) (hX' : s X' = []) (hY' : s Y' = []) (hOk : Ok s) :
    RunsLE (scan P P' X Y T X' Y' R Bad Q) s
      (s[Bad ↦ unary ((acc.map (ind rel x)).sum) ++ s Bad]) (acc.length*(10*dm+cq+19)+2) := by
  have h' := h
  nodup_ne h'
  have r1 := scanLoop_runs h hQ hS x hx acc hacc hP hX hY hT hX' hY' hOk
  let s1 := s[P ↦ []][P' ↦ ulist acc.reverse ++ s P'][Bad ↦ unary ((acc.map (ind rel x)).sum) ++ s Bad]
  have r2 := transferAll_runs (A := P') (B := P) (T := T) (by assumption) (by assumption)
    (by assumption) acc.reverse (s := s1) (by simp [s1, *]) (by simp [s1, *])
  refine (r1.seq (r2.le le_rfl)).congr rfl ?_ ?_
  · funext k
    simp only [s1,Function.update_apply]
    split_ifs <;> simp_all
  · have := sum_map_le (l := acc.reverse) (f := fun a => 2*a+4) (c := 2*dm+4)
      (fun a ha => by have := hacc a (List.mem_reverse.mp ha); omega)
    rw [List.length_reverse] at this
    ring_nf
    ring_nf at this
    omega

/-- Check the leading entry of `D` against the prefix on `P`, then move it onto `P`. -/
def step (D P P' X Y T X' Y' R Bad : K) (Q : Flow K) : Flow K :=
  .seq (peekRun D X T) (.seq (scan P P' X Y T X' Y' R Bad Q) (.seq (dropAll X) (transferRun D P T)))

/-- Count the violations of the tuple on `D` on `Bad`; `D` is restored. -/
def pairs (D P P' X Y T X' Y' R Bad : K) (Q : Flow K) : Flow K :=
  .seq (.loop (peekCode D) (step D P P' X Y T X' Y' R Bad Q)) (transferAll P D T)

theorem step_runs {D P P' X Y T X' Y' R Bad : K} (h : [D,P,P',X,Y,T,X',Y',R,Bad].Nodup)
    {Q : Flow K} {rel : ℕ → ℕ → Bool} {Ok : Store K → Prop} {dm cq : ℕ}
    (hQ : Oracle Q X Y R rel Ok dm cq) (hS : Steady [D,P,P',X,Y,T,X',Y',R,Bad] Ok)
    (x : ℕ) (hx : x < dm) (rest acc : List ℕ) (hacc : ∀ y ∈ acc, y < dm) {s : Store K}
    (hD : s D = ulist (x :: rest)) (hP : s P = ulist acc) (hP' : s P' = []) (hX : s X = [])
    (hY : s Y = []) (hT : s T = []) (hX' : s X' = []) (hY' : s Y' = []) (hOk : Ok s) :
    RunsLE (step D P P' X Y T X' Y' R Bad Q) s
      (s[D ↦ ulist rest][P ↦ ulist (x :: acc)][Bad ↦ unary ((acc.map (ind rel x)).sum) ++ s Bad])
      (5*dm+11+acc.length*(10*dm+cq+19)) := by
  have h' := h
  nodup_ne h'
  have hS' : Steady [P,P',X,Y,T,X',Y',R,Bad] Ok := hS.mono (fun A hA => by simp_all)
  have r1 := peekRun_runs (C := D) (X := X) (T := T) (by assumption) (by assumption)
    (by assumption) (s := s) (a := x) (r := ulist rest) (by simpa using hD) hT
  rw [hX,List.append_nil] at r1
  let s1 := s[X ↦ unary x]
  have r2 := scan_runs h.of_cons hQ hS' x hx acc hacc (s := s1) (by simp [s1, *])
    (by simp [s1, *]) (by simp [s1]) (by simp [s1, *]) (by simp [s1, *]) (by simp [s1, *])
    (by simp [s1, *]) (hS _ _ _ (by simp) hOk)
  let s2 := s1[Bad ↦ unary ((acc.map (ind rel x)).sum) ++ s1 Bad]
  have r3 := dropAll_eq (A := X) (unary x) (s := s2) (by simp [s2,s1, *])
  have r4 := transferRun_runs (A := D) (B := P) (T := T) (by assumption) (by assumption)
    (by assumption) (s := s2[X ↦ []]) (a := x) (r := ulist rest) (by simp [s2,s1, *])
    (by simp [s2,s1, *])
  refine ((r1.le le_rfl).seq (r2.seq ((r3.le le_rfl).seq (r4.le le_rfl)))).congr rfl ?_ ?_
  · funext k
    simp only [s2,s1,Function.update_apply]
    split_ifs <;> simp_all
  · simp only [length_unary]
    omega

theorem pairsLoop_runs {D P P' X Y T X' Y' R Bad : K} (h : [D,P,P',X,Y,T,X',Y',R,Bad].Nodup)
    {Q : Flow K} {rel : ℕ → ℕ → Bool} {Ok : Store K → Prop} {dm cq : ℕ}
    (hQ : Oracle Q X Y R rel Ok dm cq) (hS : Steady [D,P,P',X,Y,T,X',Y',R,Bad] Ok)
    (n : ℕ) (rest acc : List ℕ) (hrest : ∀ y ∈ rest, y < dm) (hacc : ∀ y ∈ acc, y < dm)
    (hn : acc.length + rest.length ≤ n) {s : Store K}
    (hD : s D = ulist rest) (hP : s P = ulist acc) (hP' : s P' = []) (hX : s X = [])
    (hY : s Y = []) (hT : s T = []) (hX' : s X' = []) (hY' : s Y' = []) (hOk : Ok s) :
    RunsLE (.loop (peekCode D) (step D P P' X Y T X' Y' R Bad Q)) s
      (s[D ↦ []][P ↦ ulist (rest.reverse ++ acc)][Bad ↦ unary (violations rel acc rest) ++ s Bad])
      (rest.length*(5*dm+12+n*(10*dm+cq+19))+1) := by
  have h' := h
  nodup_ne h'
  induction rest generalizing acc s with
  | nil =>
    refine (RunsLE.exit (t := s) ?_).congr rfl ?_ (by simp)
    · simp [peekCode,execute,hD]
    · funext k
      simp only [Function.update_apply]
      split_ifs <;> simp_all [violations]
  | cons x rest ih =>
    have e : execute (peekCode D) s = (some true,s) := by
      cases x with
      | zero => simp [peekCode,execute,hD]
      | succ x => simp [peekCode,execute,hD,unary_succ]
    have hx := hrest x (by simp)
    have v := step_runs h hQ hS x hx rest acc hacc hD hP hP' hX hY hT hX' hY' hOk
    let s1 := s[D ↦ ulist rest][P ↦ ulist (x :: acc)][Bad ↦ unary ((acc.map (ind rel x)).sum) ++ s Bad]
    have g := ih (x :: acc) (fun z hz => hrest z (by simp [hz]))
      (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hx
        · exact hacc z hz)
      (by simp only [List.length_cons] at hn ⊢; omega) (s := s1) (by simp [s1, *])
      (by simp [s1, *]) (by simp [s1, *]) (by simp [s1, *]) (by simp [s1, *]) (by simp [s1, *])
      (by simp [s1, *]) (by simp [s1, *])
      (hS _ _ _ (by simp) (hS _ _ _ (by simp) (hS _ _ _ (by simp) hOk)))
    refine (RunsLE.again e v g).congr rfl ?_ ?_
    · funext k
      simp only [s1,Function.update_apply]
      split_ifs <;> simp_all [violations,unary_append_unary]
    · have hl : acc.length ≤ n := by simp only [List.length_cons] at hn; omega
      have := Nat.mul_le_mul_right (10*dm+cq+19) hl
      rw [List.length_cons,Nat.add_one_mul rest.length]
      omega

theorem pairs_runs {D P P' X Y T X' Y' R Bad : K} (h : [D,P,P',X,Y,T,X',Y',R,Bad].Nodup)
    {Q : Flow K} {rel : ℕ → ℕ → Bool} {Ok : Store K → Prop} {dm cq : ℕ}
    (hQ : Oracle Q X Y R rel Ok dm cq) (hS : Steady [D,P,P',X,Y,T,X',Y',R,Bad] Ok)
    (w : List ℕ) (hw : ∀ y ∈ w, y < dm) {s : Store K}
    (hD : s D = ulist w) (hP : s P = []) (hP' : s P' = []) (hX : s X = [])
    (hY : s Y = []) (hT : s T = []) (hX' : s X' = []) (hY' : s Y' = []) (hOk : Ok s) :
    RunsLE (pairs D P P' X Y T X' Y' R Bad Q) s (s[Bad ↦ unary (violations rel ([] : List ℕ) w) ++ s Bad])
      (w.length*(5*dm+12+w.length*(10*dm+cq+19))+1+(w.length*(2*dm+4)+1)) := by
  have h' := h
  nodup_ne h'
  have r1 := pairsLoop_runs h hQ hS w.length w ([] : List ℕ) hw (by simp) (by simp) hD (by simpa using hP)
    hP' hX hY hT hX' hY' hOk
  let s1 := s[D ↦ []][P ↦ ulist (w.reverse ++ [])][Bad ↦ unary (violations rel ([] : List ℕ) w) ++ s Bad]
  have r2 := transferAll_runs (A := P) (B := D) (T := T) (by assumption) (by assumption)
    (by assumption) w.reverse (s := s1) (by simp [s1, *]) (by simp [s1, *])
  refine (r1.seq (r2.le le_rfl)).congr rfl ?_ ?_
  · funext k
    simp only [s1,Function.update_apply]
    split_ifs <;> simp_all
  · have := sum_map_le (l := w.reverse) (f := fun a => 2*a+4) (c := 2*dm+4)
      (fun a ha => by have := hw a (List.mem_reverse.mp ha); omega)
    rw [List.length_reverse] at this
    omega

/-- Report whether `A` is empty, leaving it unchanged. -/
def emptyCode (A : K) : Code K Bool := .take A fun
  | some b => .put A b (.jump false)
  | none => .jump true

/-- Run `p` on a tuple without violations; the count is cleared afterwards. -/
def ordered (D P P' X Y T X' Y' R Bad : K) (Q p : Flow K) : Flow K :=
  .seq (pairs D P P' X Y T X' Y' R Bad Q) (.seq (.test (emptyCode Bad) p .nop) (dropAll Bad))

theorem ordered_runs {D P P' X Y T X' Y' R Bad : K} (h : [D,P,P',X,Y,T,X',Y',R,Bad].Nodup)
    {Q p : Flow K} {rel : ℕ → ℕ → Bool} {Ok : Store K → Prop} {dm cq cp : ℕ}
    (hQ : Oracle Q X Y R rel Ok dm cq) (hS : Steady [D,P,P',X,Y,T,X',Y',R,Bad] Ok)
    (w : List ℕ) (hw : ∀ y ∈ w, y < dm) {s t : Store K}
    (hD : s D = ulist w) (hP : s P = []) (hP' : s P' = []) (hX : s X = [])
    (hY : s Y = []) (hT : s T = []) (hX' : s X' = []) (hY' : s Y' = []) (hB : s Bad = [])
    (hOk : Ok s)
    (hp : violations rel ([] : List ℕ) w = 0 → RunsLE p s t cp) (hq : violations rel ([] : List ℕ) w ≠ 0 → t = s)
    (ht : t Bad = []) :
    RunsLE (ordered D P P' X Y T X' Y' R Bad Q p) s t
      (w.length*(5*dm+12+w.length*(10*dm+cq+19))+1+(w.length*(2*dm+4)+1)+
        (cp+2+2*w.length*w.length)) := by
  have h' := h
  nodup_ne h'
  have r1 := pairs_runs h hQ hS w hw hD hP hP' hX hY hT hX' hY' hOk
  rw [hB,List.append_nil] at r1
  by_cases hv : violations rel ([] : List ℕ) w = 0
  · rw [hv,unary_zero] at r1
    have s0 : s[Bad ↦ []] = s := by rw [← hB]; simp
    rw [s0] at r1
    have e : execute (emptyCode Bad) s = (some true,s) := by
      simp [emptyCode,execute,hB]
    have r3 := dropAll_eq (A := Bad) [] (s := t) ht
    have t0 : t[Bad ↦ []] = t := by rw [← ht]; simp
    rw [t0] at r3
    refine (r1.seq ((RunsLE.yes e (hp hv)).seq (r3.le le_rfl))).mono ?_
    simp only [List.length_nil]
    omega
  · obtain ⟨v,hv'⟩ : ∃ v, violations rel ([] : List ℕ) w = v + 1 := ⟨_,(Nat.succ_pred_eq_of_ne_zero hv).symm⟩
    rw [hv'] at r1
    have e : execute (emptyCode Bad) (s[Bad ↦ unary (v+1)]) = (some false,s[Bad ↦ unary (v+1)]) := by
      simp [emptyCode,execute,unary_succ]
    have r3 := dropAll_eq (A := Bad) (unary (v+1)) (s := s[Bad ↦ unary (v+1)]) (by simp)
    have s0 : (s[Bad ↦ unary (v+1)])[Bad ↦ []] = s := by rw [← hB]; simp
    rw [s0] at r3
    rw [hq hv]
    refine (r1.seq ((RunsLE.no e (Runs.nop.le le_rfl)).seq (r3.le le_rfl))).mono ?_
    have := violations_le rel ([] : List ℕ) w
    simp only [List.length_nil,zero_add] at this
    simp only [length_unary]
    omega

end HasseCounting.Stack.Odometer
