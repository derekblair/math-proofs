import HasseOdometer

/-! Bounded-degree offset vectors on stacks. A sweep over the tuples of
`r` digits at most `M` runs its body only on the tuples whose digit sum
is at most `M`. These tuples are exactly the offset vectors of degree at
most `M`, and each of them is met in exactly one round. -/
namespace HasseCounting.Stack.Odometer
open CoMoMContraction

/-! ### Tuples as offset vectors -/

/-- The vector of a tuple. -/
def vector (r : ℕ) (w : List ℕ) : Fin r → ℕ := fun i => w.getD i 0

theorem ofFn_vector {r : ℕ} {w : List ℕ} (h : w.length = r) : List.ofFn (vector r w) = w := by
  subst h
  conv_rhs => rw [← List.ofFn_getElem (xs := w)]
  congr 1
  funext i
  exact List.getD_eq_getElem _ _ i.isLt

theorem deg_vector {r : ℕ} {w : List ℕ} (h : w.length = r) : deg (vector r w) = w.sum := by
  rw [deg,← List.sum_ofFn,ofFn_vector h]

/-- The offset vectors of degree at most `M` in `r` coordinates. -/
def offsetSet (r M : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (M+1)).filter fun a => deg a ≤ M

theorem le_deg {r : ℕ} (a : Fin r → ℕ) (i : Fin r) : a i ≤ deg a :=
  Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem mem_offsetSet {r M : ℕ} {a : Fin r → ℕ} : a ∈ offsetSet r M ↔ deg a ≤ M := by
  simp only [offsetSet,Finset.mem_filter,Fintype.mem_piFinset,Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have := le_deg a i
  omega

/-- The tuple met in round `j` of a sweep over `r` digits at most `M`. -/
abbrev tuple (M r j : ℕ) : List ℕ := unrank (M+1) r ((M+1)^r-1-j)

theorem sum_tuple_le (M r j : ℕ) : (tuple M r j).sum ≤ r*M := by
  have h := List.sum_le_length_nsmul (tuple M r j) M (fun d hd => by
    have := unrank_lt (Nat.succ_pos M) r _ d hd
    omega)
  rwa [length_unrank,smul_eq_mul] at h

/-- Summing over the rounds whose tuple has digit sum at most `M` is summing
over the offset vectors of degree at most `M`. -/
theorem sum_rounds {α : Type*} [AddCommMonoid α] (M r : ℕ) (f : (Fin r → ℕ) → α) :
    ∑ j ∈ Finset.range ((M+1)^r),
      (if (tuple M r j).sum ≤ M then f (vector r (tuple M r j)) else 0) =
      ∑ a ∈ offsetSet r M, f a := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => vector r (tuple M r j)) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj
    rw [mem_offsetSet,deg_vector (length_unrank _ _ _)]
    exact hj.2
  · intro j hj j' hj' e
    rw [Finset.mem_filter,Finset.mem_range] at hj hj'
    have := congrArg List.ofFn e
    rw [ofFn_vector (length_unrank _ _ _),ofFn_vector (length_unrank _ _ _)] at this
    exact visits_injective hj.1 hj'.1 this
  · intro a ha
    rw [mem_offsetSet] at ha
    have hd : Digits (M+1) r (List.ofFn a) := by
      refine ⟨List.length_ofFn,fun d hd => ?_⟩
      simp only [List.mem_ofFn] at hd
      obtain ⟨i,rfl⟩ := hd
      have := le_deg a i
      omega
    obtain ⟨j,hj,e⟩ := (visits (pow_pos (Nat.succ_pos M) r) _).mp hd
    replace e : tuple M r j = List.ofFn a := e
    refine ⟨j,?_,?_⟩
    · rw [Finset.mem_filter,Finset.mem_range]
      refine ⟨hj,?_⟩
      rw [e,List.sum_ofFn]
      exact ha
    · funext i
      simp [e,vector]
  · intro j _
    rfl

/-! ### The degree filter on stacks -/

variable {K : Type} [DecidableEq K]

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

/-- Move one bit of `D` to `T`, copying a true bit onto `S`. -/
def sumCode (D S T : K) : Code K Bool := .take D fun
  | some true => .put T true (.put S true (.jump true))
  | some false => .put T false (.jump true)
  | none => .jump false

/-- Push the sum of the digits on `D` onto `S` in unary; `D` is restored through `T`. -/
def digitSum (D S T : K) : Flow K := .seq (.loop (sumCode D S T) .nop) (moveAll T D)

theorem count_ulist (w : List ℕ) : (ulist w).count true = w.sum := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [List.count_append,ih,unary]

theorem sum_loop {D S T : K} (hDS : D ≠ S) (hDT : D ≠ T) (hST : S ≠ T) (x : List Bool)
    {s : Store K} (hD : s D = x) :
    Runs (.loop (sumCode D S T) .nop) s
      (s[D ↦ []][T ↦ x.reverse ++ s T][S ↦ unary (x.count true) ++ s S]) (x.length+1) := by
  induction x generalizing s with
  | nil =>
    refine (Runs.exit (t := s) ?_).congr ?_ rfl
    · simp [sumCode,execute,hD]
    · funext k
      simp only [Function.update_apply]
      split_ifs <;> simp_all
  | cons b x ih =>
    cases b with
    | true =>
      let s1 := s[D ↦ x][T ↦ true :: s[D ↦ x] T][S ↦ true :: s[D ↦ x][T ↦ true :: s[D ↦ x] T] S]
      have e : execute (sumCode D S T) s = (some true,s1) := by
        simp only [sumCode,execute,hD,List.head?_cons,List.tail_cons,s1]
      have g := ih (s := s1) (by simp [s1,hDT,hDS])
      refine (Runs.again e Runs.nop g).congr ?_ (by simp)
      funext k
      simp only [s1,Function.update_apply]
      split_ifs <;> simp_all [unary_succ]
    | false =>
      let s1 := s[D ↦ x][T ↦ false :: s[D ↦ x] T]
      have e : execute (sumCode D S T) s = (some true,s1) := by
        simp only [sumCode,execute,hD,List.head?_cons,List.tail_cons,s1]
      have g := ih (s := s1) (by simp [s1,hDT])
      refine (Runs.again e Runs.nop g).congr ?_ (by simp)
      funext k
      simp only [s1,Function.update_apply]
      split_ifs <;> simp_all

theorem digitSum_runs {D S T : K} (hDS : D ≠ S) (hDT : D ≠ T) (hST : S ≠ T) (w : List ℕ)
    {s : Store K} (hD : s D = ulist w) (hT : s T = []) :
    Runs (digitSum D S T) s (s[S ↦ unary w.sum ++ s S]) (2*(ulist w).length+2) := by
  have hT' : (s[D ↦ []][T ↦ (ulist w).reverse ++ s T][S ↦ unary ((ulist w).count true) ++ s S]) T
      = (ulist w).reverse := by simp [hST.symm,hT]
  refine ((sum_loop hDS hDT hST _ hD).seq (moveAll_runs hDT.symm _)).congr ?_
    (by rw [hT',List.length_reverse]; omega)
  rw [hT',count_ulist]
  funext k
  simp only [Function.update_apply]
  split_ifs <;> simp_all

/-- Pop a bit of `R` and report it. -/
def popCode (R : K) : Code K Bool := .take R fun
  | some b => .jump b
  | none => .jump false

/-- Run `p` if the bit on top of `R` is true; the bit is consumed either way. -/
def guard (R : K) (p : Flow K) : Flow K := .test (popCode R) p .nop

/-- Push on `R` whether the digit sum of `D` is at most the unary number on `Mx`. -/
def degreeTest (D S T Mx S' M' R : K) : Flow K :=
  .seq (digitSum D S T) (.seq (cmpFlow S Mx S' M' R (fun o => o != .gt)) (dropAll S))

theorem compare_ne_gt (a b : ℕ) : (compare a b != .gt) = decide (a ≤ b) := by
  rcases lt_trichotomy a b with h | h | h
  · simp [Nat.compare_eq_lt.mpr h,h.le]
  · simp [h]
  · simp [Nat.compare_eq_gt.mpr h,Nat.not_le.mpr h]

def degreeTicks (w : List ℕ) (M : ℕ) :=
  2*(w.sum+w.length)+2 + (3*min w.sum M+3 + (w.sum+1))

theorem degreeTicks_le (w : List ℕ) (M : ℕ) :
    degreeTicks w M ≤ 6*w.sum+2*w.length+6 := by
  unfold degreeTicks
  have := min_le_left w.sum M
  omega

theorem degreeTest_exact {D S T Mx S' M' R : K} (h : [D,S,T,Mx,S',M',R].Nodup) (w : List ℕ)
    (M : ℕ) {s : Store K} (hD : s D = ulist w) (hS : s S = []) (hT : s T = [])
    (hM : s Mx = unary M) (hS' : s S' = []) (hM' : s M' = []) :
    Runs (degreeTest D S T Mx S' M' R) s (s[R ↦ decide (w.sum ≤ M) :: s R])
      (degreeTicks w M) := by
  nodup_ne h
  have r1 := digitSum_runs (S := S) (by assumption) (by assumption) (by assumption) w hD hT
  let s1 := s[S ↦ unary w.sum ++ s S]
  have r2 := cmpFlow_runs (X := S) (Y := Mx) (X' := S') (Y' := M') (R := R)
    ⟨by assumption,by assumption,by assumption,by assumption,by assumption,by assumption,
      by assumption,by assumption,by assumption,by assumption⟩ (fun o => o != .gt)
    (x := w.sum) (y := M) (s := s1) (by simp [s1,hS]) (by simp [s1, *]) (by simp [s1, *])
    (by simp [s1, *])
  have r3 := dropAll_eq (A := S) (unary w.sum)
    (s := s1[R ↦ (compare w.sum M != .gt) :: s1 R]) (by simp [s1, *])
  refine (r1.seq (r2.seq r3)).congr ?_ ?_
  · rw [compare_ne_gt]
    funext k
    simp only [s1,Function.update_apply]
    split_ifs <;> simp_all
  · simp only [degreeTicks,length_ulist,length_unary]

theorem degreeTest_runs {D S T Mx S' M' R : K} (h : [D,S,T,Mx,S',M',R].Nodup) (w : List ℕ)
    (M : ℕ) {s : Store K} (hD : s D = ulist w) (hS : s S = []) (hT : s T = [])
    (hM : s Mx = unary M) (hS' : s S' = []) (hM' : s M' = []) :
    RunsLE (degreeTest D S T Mx S' M' R) s (s[R ↦ decide (w.sum ≤ M) :: s R])
      (6*w.sum+2*w.length+6) :=
  (degreeTest_exact h w M hD hS hT hM hS' hM').le (degreeTicks_le w M)

/-- Run `p` when the digit sum of `D` is at most the unary number on `Mx`. -/
def bounded (D S T Mx S' M' R : K) (p : Flow K) : Flow K :=
  .seq (degreeTest D S T Mx S' M' R) (guard R p)

def boundedTicks (w : List ℕ) (M cp : ℕ) :=
  degreeTicks w M + ((if w.sum ≤ M then cp else 0) + 1)

theorem bounded_exact {D S T Mx S' M' R : K} (h : [D,S,T,Mx,S',M',R].Nodup) {p : Flow K}
    (w : List ℕ) (M : ℕ) {s t : Store K} {cp : ℕ} (hD : s D = ulist w) (hS : s S = [])
    (hT : s T = []) (hM : s Mx = unary M) (hS' : s S' = []) (hM' : s M' = [])
    (hp : w.sum ≤ M → Runs p s t cp) (hq : ¬ w.sum ≤ M → t = s) :
    Runs (bounded D S T Mx S' M' R p) s t (boundedTicks w M cp) := by
  have r1 := degreeTest_exact h w M hD hS hT hM hS' hM'
  by_cases hw : w.sum ≤ M
  · have e : execute (popCode R) (s[R ↦ decide (w.sum ≤ M) :: s R]) = (some true,s) := by
      simp [popCode,execute,hw]
    rw [boundedTicks,ite_eq_left hw]
    exact r1.seq (Runs.yes e (hp hw))
  · have e : execute (popCode R) (s[R ↦ decide (w.sum ≤ M) :: s R]) = (some false,s) := by
      simp [popCode,execute,hw]
    rw [hq hw,boundedTicks,ite_eq_right hw]
    exact r1.seq (Runs.no e Runs.nop)

theorem bounded_runs {D S T Mx S' M' R : K} (h : [D,S,T,Mx,S',M',R].Nodup) {p : Flow K}
    (w : List ℕ) (M : ℕ) {s t : Store K} {cp : ℕ} (hD : s D = ulist w) (hS : s S = [])
    (hT : s T = []) (hM : s Mx = unary M) (hS' : s S' = []) (hM' : s M' = [])
    (hp : w.sum ≤ M → RunsLE p s t cp) (hq : ¬ w.sum ≤ M → t = s) :
    RunsLE (bounded D S T Mx S' M' R p) s t (6*w.sum+2*w.length+7+cp) := by
  have le := degreeTicks_le w M
  by_cases hw : w.sum ≤ M
  · obtain ⟨m,hm,run⟩ := hp hw
    exact (bounded_exact h w M hD hS hT hM hS' hM' (fun _ => run) hq).le
      (by rw [boundedTicks,ite_eq_left hw]; omega)
  · exact (bounded_exact h (p := p) (cp := 0) w M hD hS hT hM hS' hM'
      (fun hv => (hw hv).elim) hq).le (by rw [boundedTicks,ite_eq_right hw]; omega)

/-- Run `p` once for every offset vector of degree at most `M` in `r`
coordinates. The digit bound `M` on `B` serves both the odometer and the
degree test. -/
def offsetSweep (D E B T F S S' M' R : K) (p : Flow K) : Flow K :=
  sweep D E B T F (bounded D S T B S' M' R p)

def offsetTicks (M r : ℕ) (cp : ℕ → ℕ) :=
  (∑ j ∈ Finset.range ((M+1)^r),
    (boundedTicks (tuple M r j) M (cp j) + decrementTicks (M+1) (tuple M r j) + 1)) + 1

theorem offsetSweep_exact {D E B T F S S' M' R : K} (h : [D,E,B,T,F,S,S',M',R].Nodup)
    {p : Flow K} {M r : ℕ} {cp : ℕ → ℕ} (G : ℕ → Store K)
    (hD : ∀ j < (M+1)^r, G j D = ulist (tuple M r j))
    (hDN : G ((M+1)^r) D = ulist (unrank (M+1) r ((M+1)^r-1)))
    (hE : ∀ j ≤ (M+1)^r, G j E = []) (hB : ∀ j ≤ (M+1)^r, G j B = unary M)
    (hT : ∀ j ≤ (M+1)^r, G j T = []) (hF : ∀ j ≤ (M+1)^r, G j F = [])
    (hS : ∀ j ≤ (M+1)^r, G j S = []) (hS' : ∀ j ≤ (M+1)^r, G j S' = [])
    (hM' : ∀ j ≤ (M+1)^r, G j M' = [])
    (body : ∀ j < (M+1)^r, (tuple M r j).sum ≤ M →
      Runs p (G j) ((G (j+1))[D ↦ G j D]) (cp j))
    (skip : ∀ j < (M+1)^r, ¬ (tuple M r j).sum ≤ M → (G (j+1))[D ↦ G j D] = G j) :
    Runs (offsetSweep D E B T F S S' M' R p) (G 0) (G ((M+1)^r)) (offsetTicks M r cp) := by
  have h' := h
  nodup_ne h'
  have regs : Regs D E B T F :=
    ⟨by assumption,by assumption,by assumption,by assumption,by assumption,by assumption,
      by assumption,by assumption,by assumption,by assumption⟩
  obtain ⟨P,init,go,step,stop⟩ := sweep_control_exact regs (b := M+1) (m := r)
    (pow_pos (Nat.succ_pos M) r) G hD hDN hE (fun j hj => by simpa using hB j hj) hT hF
  have hl : [D,S,T,B,S',M',R].Nodup := by nodup_intro
  rw [← init]
  refine Runs.loop_of (c := running F)
    (p := .seq (bounded D S T B S' M' R p) (decrement D E B T F))
    ((M+1)^r) P G (fun j => boundedTicks (tuple M r j) M (cp j) +
      decrementTicks (M+1) (tuple M r j)) go ?_ stop
  intro j hj
  exact (bounded_exact hl (p := p) (tuple M r j) M (s := G j) (cp := cp j)
    (t := (G (j+1))[D ↦ G j D]) (hD j hj) (hS j hj.le) (hT j hj.le)
    (hB j hj.le) (hS' j hj.le) (hM' j hj.le) (body j hj) (skip j hj)).seq (step j hj)

theorem offsetSweep_runs {D E B T F S S' M' R : K} (h : [D,E,B,T,F,S,S',M',R].Nodup)
    {p : Flow K} {M r cp : ℕ} (G : ℕ → Store K)
    (hD : ∀ j < (M+1)^r, G j D = ulist (tuple M r j))
    (hDN : G ((M+1)^r) D = ulist (unrank (M+1) r ((M+1)^r-1)))
    (hE : ∀ j ≤ (M+1)^r, G j E = []) (hB : ∀ j ≤ (M+1)^r, G j B = unary M)
    (hT : ∀ j ≤ (M+1)^r, G j T = []) (hF : ∀ j ≤ (M+1)^r, G j F = [])
    (hS : ∀ j ≤ (M+1)^r, G j S = []) (hS' : ∀ j ≤ (M+1)^r, G j S' = [])
    (hM' : ∀ j ≤ (M+1)^r, G j M' = [])
    (body : ∀ j < (M+1)^r, (tuple M r j).sum ≤ M →
      RunsLE p (G j) ((G (j+1))[D ↦ G j D]) cp)
    (skip : ∀ j < (M+1)^r, ¬ (tuple M r j).sum ≤ M → (G (j+1))[D ↦ G j D] = G j) :
    RunsLE (offsetSweep D E B T F S S' M' R p) (G 0) (G ((M+1)^r))
      ((M+1)^r*(cp+6*(r*M)+2*r+7+r*(2*(M+1)+6)+5)+1) := by
  have h' := h
  nodup_ne h'
  refine sweep_runs (b := M+1) (m := r) (cb := cp+6*(r*M)+2*r+7)
    ⟨by assumption,by assumption,by assumption,by assumption,by assumption,by assumption,
      by assumption,by assumption,by assumption,by assumption⟩ (pow_pos (Nat.succ_pos M) r) G hD
    hDN hE
    (fun j hj => by simpa using hB j hj) hT hF fun j hj => ?_
  have hl : [D,S,T,B,S',M',R].Nodup := by nodup_intro
  have rb := bounded_runs hl (p := p) (tuple M r j) M (s := G j)
    (t := (G (j+1))[D ↦ G j D]) (cp := cp) (hD j hj) (hS j hj.le) (hT j hj.le) (hB j hj.le)
    (hS' j hj.le) (hM' j hj.le) (body j hj) (skip j hj)
  refine rb.mono ?_
  have := sum_tuple_le M r j
  rw [length_unrank]
  omega

end HasseCounting.Stack.Odometer
