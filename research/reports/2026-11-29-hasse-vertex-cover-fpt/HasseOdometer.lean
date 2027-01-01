import HasseUnaryFlow

/-! An odometer on one stack. A tuple of `m` digits below `b` lies on a
stack as a list of unary numbers, least significant digit on top. One
decrement step takes the tuple of rank `r > 0` to the tuple of rank
`r-1`, and the tuple of rank `0` back to the last tuple while raising a
flag. A sweep therefore runs its body once for every tuple, in `b^m`
rounds, from the last tuple down to the tuple of zeros. -/
namespace HasseCounting.Stack.Odometer

/-! ### Tuples and ranks -/

/-- The tuple of rank `r`: `m` little-endian base-`b` digits. -/
def unrank (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m+1, r => r % b :: unrank b m (r / b)

/-- The rank of a tuple. -/
def rank (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: w => d + b * rank b w

/-- Cyclic predecessor: borrow through the leading zero digits. -/
def dec (b : ℕ) : List ℕ → List ℕ
  | [] => []
  | 0 :: w => (b-1) :: dec b w
  | (d+1) :: w => d :: w

/-- Whether the predecessor wraps around, that is every digit is zero. -/
def wraps : List ℕ → Bool
  | [] => true
  | 0 :: w => wraps w
  | (_+1) :: _ => false

/-- The tuples of `m` digits below `b`. -/
def Digits (b m : ℕ) (w : List ℕ) : Prop := w.length = m ∧ ∀ d ∈ w, d < b

theorem length_unrank (b m r : ℕ) : (unrank b m r).length = m := by
  induction m generalizing r with
  | zero => rfl
  | succ m ih => simp [unrank,ih]

theorem unrank_lt {b : ℕ} (hb : 0 < b) (m r : ℕ) : ∀ d ∈ unrank b m r, d < b := by
  induction m generalizing r with
  | zero => simp [unrank]
  | succ m ih =>
    intro d hd
    simp only [unrank,List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact Nat.mod_lt _ hb
    · exact ih _ d hd

theorem digits_unrank {b : ℕ} (hb : 0 < b) (m r : ℕ) : Digits b m (unrank b m r) :=
  ⟨length_unrank b m r,unrank_lt hb m r⟩

theorem pos_of_lt_pow {b m r : ℕ} (hr : r < b^(m+1)) : 0 < b := by
  rcases Nat.eq_zero_or_pos b with h | h
  · subst h
    simp at hr
  · exact h

theorem rank_unrank (b m r : ℕ) (hr : r < b^m) : rank b (unrank b m r) = r := by
  induction m generalizing r with
  | zero => simp [unrank,rank] at hr ⊢; omega
  | succ m ih =>
    have hb := pos_of_lt_pow hr
    have hq : r / b < b^m := by rw [Nat.div_lt_iff_lt_mul hb,← pow_succ]; exact hr
    simp only [unrank,rank,ih _ hq]
    exact Nat.mod_add_div r b

theorem rank_lt {b : ℕ} {w : List ℕ} (hw : ∀ d ∈ w, d < b) : rank b w < b^w.length := by
  induction w with
  | nil => simp [rank]
  | cons d w ih =>
    have h1 := hw d (by simp)
    have h2 := ih (fun e he => hw e (by simp [he]))
    have h3 : (rank b w + 1) * b ≤ b^w.length * b := Nat.mul_le_mul_right _ h2
    simp only [rank,List.length_cons,pow_succ]
    nlinarith

theorem unrank_rank {b : ℕ} {w : List ℕ} (hw : ∀ d ∈ w, d < b) :
    unrank b w.length (rank b w) = w := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    have h1 := hw d (by simp)
    have hb : 0 < b := by omega
    simp only [List.length_cons,unrank,rank]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h1,Nat.add_mul_div_left _ _ hb,
      Nat.div_eq_of_lt h1,zero_add,ih (fun e he => hw e (by simp [he]))]

theorem unrank_injective {b m r r' : ℕ} (hr : r < b^m) (hr' : r' < b^m)
    (h : unrank b m r = unrank b m r') : r = r' := by
  rw [← rank_unrank b m r hr,← rank_unrank b m r' hr',h]

theorem unrank_zero (b m : ℕ) : unrank b m 0 = List.replicate m 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [unrank,ih,List.replicate_succ]

theorem dec_zeros (b c : ℕ) (w : List ℕ) :
    dec b (List.replicate c 0 ++ w) = List.replicate c (b-1) ++ dec b w := by
  induction c with
  | zero => rfl
  | succ c ih => simp [List.replicate_succ,dec,ih]

theorem wraps_zeros (c : ℕ) (w : List ℕ) : wraps (List.replicate c 0 ++ w) = wraps w := by
  induction c with
  | zero => rfl
  | succ c ih => simp [List.replicate_succ,wraps,ih]

theorem rank_replicate {b : ℕ} (hb : 0 < b) (m : ℕ) :
    rank b (List.replicate m (b-1)) = b^m - 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ,rank,ih,pow_succ]
    have : 1 ≤ b^m := Nat.one_le_pow _ _ hb
    have : b ≤ b^m * b := Nat.le_mul_of_pos_left b (by omega)
    rw [Nat.mul_sub_one,mul_comm b (b^m)]
    omega

theorem unrank_last {b : ℕ} (hb : 0 < b) (m : ℕ) :
    unrank b m (b^m - 1) = List.replicate m (b-1) := by
  have h := unrank_rank (b := b) (w := List.replicate m (b-1)) (fun d hd => by
    rw [List.eq_of_mem_replicate hd]; omega)
  rwa [List.length_replicate,rank_replicate hb] at h

theorem dec_unrank {b m r : ℕ} (hr : r < b^m) (h0 : 0 < r) :
    dec b (unrank b m r) = unrank b m (r-1) := by
  induction m generalizing r with
  | zero => simp at hr; omega
  | succ m ih =>
    have hb := pos_of_lt_pow hr
    have hq : r / b < b^m := by rw [Nat.div_lt_iff_lt_mul hb,← pow_succ]; exact hr
    have dm := Nat.div_add_mod r b
    have ml := Nat.mod_lt r hb
    simp only [unrank]
    rcases Nat.eq_zero_or_pos (r % b) with hz | hz
    · have hq0 : 0 < r / b := by
        rcases Nat.eq_zero_or_pos (r / b) with h | h
        · rw [h] at dm; omega
        · exact h
      have hbq : b ≤ b * (r / b) := Nat.le_mul_of_pos_right b hq0
      have u := (Nat.div_mod_unique hb (a := r-1) (d := r/b-1) (c := b-1)).mpr
        ⟨by rw [Nat.mul_sub_one]; omega,by omega⟩
      rw [hz,dec,ih hq hq0,u.1,u.2]
    · obtain ⟨d,hd⟩ : ∃ d, r % b = d + 1 := ⟨r % b - 1,by omega⟩
      have u := (Nat.div_mod_unique hb (a := r-1) (d := r/b) (c := d)).mpr ⟨by omega,by omega⟩
      rw [hd,dec,u.1,u.2]

theorem dec_unrank_zero {b : ℕ} (hb : 0 < b) (m : ℕ) :
    dec b (unrank b m 0) = unrank b m (b^m - 1) := by
  have := dec_zeros b m []
  simp only [List.append_nil,dec] at this
  rw [unrank_zero,this,unrank_last hb]

theorem dec_unrank_zero' {b m : ℕ} (hb : 0 < b^m) :
    dec b (unrank b m 0) = unrank b m (b^m - 1) := by
  rcases Nat.eq_zero_or_pos b with h | h
  · subst h
    cases m with
    | zero => rfl
    | succ m => simp at hb
  · exact dec_unrank_zero h m

theorem rank_eq_zero_of_wraps {b : ℕ} {w : List ℕ} (h : wraps w = true) : rank b w = 0 := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    cases d with
    | zero => simp [rank,ih (by simpa [wraps] using h)]
    | succ d => simp [wraps] at h

theorem wraps_unrank {b m r : ℕ} (hr : r < b^m) : wraps (unrank b m r) = decide (r = 0) := by
  by_cases h : r = 0
  · subst h
    have := wraps_zeros m []
    rw [List.append_nil] at this
    simp [unrank_zero,this,wraps]
  · rw [decide_eq_false h]
    by_contra c
    rw [Bool.not_eq_false] at c
    have := rank_eq_zero_of_wraps (b := b) c
    rw [rank_unrank b m r hr] at this
    exact h this

/-- Split off the leading zero digits. -/
theorem split_zeros (w : List ℕ) : ∃ c w', w = List.replicate c 0 ++ w' ∧ w'.head? ≠ some 0 := by
  induction w with
  | nil => exact ⟨0,[],rfl,by simp⟩
  | cons d w ih =>
    cases d with
    | zero =>
      obtain ⟨c,w',e,h⟩ := ih
      exact ⟨c+1,w',by simp [e,List.replicate_succ],h⟩
    | succ d => exact ⟨0,(d+1) :: w,rfl,by simp⟩

theorem unrank_lt_of_pow {b m : ℕ} (hb : 0 < b^m) (r : ℕ) : ∀ d ∈ unrank b m r, d < b := by
  rcases Nat.eq_zero_or_pos b with h | h
  · subst h
    cases m with
    | zero => simp [unrank]
    | succ m => simp at hb
  · exact unrank_lt h m r

/-- Round `j` of a sweep visits the tuple of rank `b^m-1-j`; every tuple is visited. -/
theorem visits {b m : ℕ} (hb : 0 < b^m) (w : List ℕ) :
    Digits b m w ↔ ∃ j < b^m, unrank b m (b^m-1-j) = w := by
  constructor
  · rintro ⟨hl,hw⟩
    have hr := rank_lt hw
    rw [hl] at hr
    refine ⟨b^m-1-rank b w,by omega,?_⟩
    rw [show b^m-1-(b^m-1-rank b w) = rank b w by omega,← hl,unrank_rank hw]
  · rintro ⟨j,-,rfl⟩
    exact ⟨length_unrank b m _,unrank_lt_of_pow hb _⟩

/-- Different rounds visit different tuples. -/
theorem visits_injective {b m j j' : ℕ} (hj : j < b^m) (hj' : j' < b^m)
    (h : unrank b m (b^m-1-j) = unrank b m (b^m-1-j')) : j = j' := by
  have := unrank_injective (by omega) (by omega) h
  omega

/-! ### The odometer on stacks -/

variable {K : Type} [DecidableEq K]

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

/-- Remove a zero digit from the top of `D`, reporting whether there was one. -/
def zeroTop (D : K) : Code K Bool := .take D fun
  | some false => .jump true
  | some true => .put D true (.jump false)
  | none => .jump false

/-- Remove one unit from a positive top digit of `D`, reporting whether there was one. -/
def unitTop (D : K) : Code K Bool := .take D fun
  | some true => .jump true
  | some false => .put D false (.jump false)
  | none => .jump false

/-- Drop the leading zero digits of `D`, counting them in unary on `E`. -/
def borrow (D E : K) : Flow K := .loop (zeroTop D) (put E true)

/-- Push one digit `b-1`, held as a bare unary number on `B`, for every cell of `E`. -/
def refill (D E B T : K) : Flow K := .loop (dropAllCode E) (.seq (put D false) (copyAll B D T))

/-- One decrement step; on wrapping around it raises the flag `F`. -/
def decrement (D E B T F : K) : Flow K :=
  .seq (borrow D E) (.seq (.test (unitTop D) .nop (put F true)) (refill D E B T))

/-- Report whether the flag `F` is down; a raised flag is lowered. -/
def running (F : K) : Code K Bool := .take F fun
  | some _ => .jump false
  | none => .jump true

/-- Run `p` once for every tuple, from the last tuple down to the tuple of zeros. -/
def sweep (D E B T F : K) (p : Flow K) : Flow K :=
  .loop (running F) (.seq p (decrement D E B T F))

/-- Lay out the last tuple, `m` digits `b-1`, from a unary count `m` on `M`. -/
def start (D E B T M : K) : Flow K := .seq (copyAll M E T) (refill D E B T)

/-- Distinct stacks of an odometer. -/
structure Regs (D E B T F : K) : Prop where
  de : D ≠ E
  db : D ≠ B
  dt : D ≠ T
  df : D ≠ F
  eb : E ≠ B
  et : E ≠ T
  ef : E ≠ F
  bt : B ≠ T
  bf : B ≠ F
  tf : T ≠ F

theorem borrow_runs {D E : K} (hDE : D ≠ E) (c : ℕ) (w : List ℕ) (hw : w.head? ≠ some 0)
    {s : Store K} (hD : s D = ulist (List.replicate c 0 ++ w)) :
    Runs (borrow D E) s (s[D ↦ ulist w][E ↦ unary c ++ s E]) (2*c+1) := by
  induction c generalizing s with
  | zero =>
    have e : execute (zeroTop D) s = (some false,s) := by
      cases w with
      | nil => simp at hD; simp [zeroTop,execute,hD]
      | cons d w =>
        cases d with
        | zero => simp at hw
        | succ d =>
          simp only [List.replicate_zero,List.nil_append,ulist_cons,unary_succ,
            List.cons_append] at hD
          simp [zeroTop,execute,hD]
    refine (Runs.exit e).congr ?_ rfl
    simp only [List.replicate_zero,List.nil_append] at hD
    rw [← hD]
    simp
  | succ c ih =>
    have hD' : s D = false :: ulist (List.replicate c 0 ++ w) := by
      rw [hD,List.replicate_succ]; rfl
    have e : execute (zeroTop D) s = (some true,s[D ↦ ulist (List.replicate c 0 ++ w)]) := by
      simp [zeroTop,execute,hD']
    let s1 := s[D ↦ ulist (List.replicate c 0 ++ w)]
    have g := ih (s := s1[E ↦ true :: s1 E]) (by simp [s1,hDE])
    refine (Runs.again e (put_runs E true s1) g).congr ?_ (by omega)
    funext k
    simp only [s1,Function.update_apply]
    split_ifs <;> simp_all [unary_succ]

theorem ulist_replicate_succ (c a : ℕ) (x : List Bool) :
    ulist (List.replicate (c+1) a) ++ x = ulist (List.replicate c a) ++ (unary a ++ false :: x) := by
  rw [List.replicate_succ',ulist_append]
  simp

theorem refill_runs {D E B T : K} (hDE : D ≠ E) (hDB : D ≠ B) (hDT : D ≠ T) (hEB : E ≠ B)
    (hET : E ≠ T) (hBT : B ≠ T) (b c : ℕ) {s : Store K} (hE : s E = unary c)
    (hB : s B = unary (b-1)) (hT : s T = []) :
    Runs (refill D E B T) s (s[E ↦ []][D ↦ ulist (List.replicate c (b-1)) ++ s D])
      (c*(2*(b-1)+4)+1) := by
  induction c generalizing s with
  | zero =>
    have e : execute (dropAllCode E) s = (some false,s) := by
      simp at hE
      simp [dropAllCode,execute,hE]
    refine (Runs.exit e).congr ?_ (by simp)
    simp at hE
    rw [← hE]
    simp
  | succ c ih =>
    have e : execute (dropAllCode E) s = (some true,s[E ↦ unary c]) := by
      simp [dropAllCode,execute,hE,unary_succ]
    let s1 := s[E ↦ unary c]
    have b1 := (put_runs D false s1).seq (copyAll_runs hDB.symm hBT hDT
      (s := s1[D ↦ false :: s1 D]) (by simp [s1,hDT.symm,hET.symm,hT]))
    have g := ih (s := (s1[D ↦ false :: s1 D])[D ↦ ((s1[D ↦ false :: s1 D]) B).reverse ++
      (s1[D ↦ false :: s1 D]) D]) (by simp [s1,hDE.symm]) (by simp [s1,hDB.symm,hEB.symm,hB])
      (by simp [s1,hDT.symm,hET.symm,hT])
    refine (Runs.again e b1 g).congr ?_ ?_
    · have hBs : (s1[D ↦ false :: s1 D]) B = unary (b-1) := by simp [s1,hDB.symm,hEB.symm,hB]
      rw [hBs]
      funext k
      simp only [s1,Function.update_apply]
      split_ifs <;> simp_all [ulist_replicate_succ]
    · simp [s1,hDB.symm,hEB.symm,hB]
      ring

/-- Only the low zero digits are borrowed and refilled. The empty
tuple also wraps, with a flag push but no refills. -/
def borrows : List ℕ → ℕ
  | 0 :: xs => borrows xs + 1
  | _ => 0

theorem borrows_eq (c : ℕ) (w : List ℕ) (h : w.head? ≠ some 0) :
    borrows (List.replicate c 0 ++ w) = c := by
  induction c with
  | zero =>
    cases w with
    | nil => rfl
    | cons d xs => cases d with
      | zero => simp at h
      | succ d => rfl
  | succ c ih => simp only [List.replicate_succ,List.cons_append,borrows,ih]

def decrementTicks (b : ℕ) (w : List ℕ) :=
  borrows w * (2*(b-1)+6) + (if wraps w then 4 else 3)

theorem decrementTicks_le (b : ℕ) (w : List ℕ) :
    decrementTicks b w ≤ w.length*(2*b+6)+4 := by
  obtain ⟨c,w',rfl,h⟩ := split_zeros w
  unfold decrementTicks
  rw [borrows_eq c w' h]
  exact Nat.add_le_add (Nat.mul_le_mul (by simp) (by omega)) (by split <;> decide)

theorem decrement_exact {D E B T F : K} (h : Regs D E B T F) (b : ℕ) (w : List ℕ)
    {s : Store K} (hD : s D = ulist w) (hE : s E = []) (hB : s B = unary (b-1))
    (hT : s T = []) :
    Runs (decrement D E B T F) s
      (s[D ↦ ulist (dec b w)][F ↦ (if wraps w then [true] else []) ++ s F])
      (decrementTicks b w) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_⟩ := h
  add_symm_ne
  obtain ⟨c,w',rfl,hw'⟩ := split_zeros w
  have r1 := borrow_runs (E := E) (by assumption) c w' hw' hD
  rw [hE,List.append_nil] at r1
  rw [decrementTicks,borrows_eq c w' hw',dec_zeros,wraps_zeros]
  let s1 := s[D ↦ ulist w'][E ↦ unary c]
  cases w' with
  | nil =>
    have hs1 : s1 D = [] := by simp [s1,‹D ≠ E›]
    have e : execute (unitTop D) s1 = (some false,s1) := by
      simp only [unitTop,execute,hs1,List.head?_nil,List.tail_nil]
      rw [← hs1]
      simp
    have r3 := refill_runs (D := D) (E := E) (B := B) (T := T) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) b c
      (s := s1[F ↦ true :: s1 F]) (by simp [s1, *]) (by simp [s1, *]) (by simp [s1, *])
    refine (r1.seq ((Runs.no e (put_runs F true s1)).seq r3)).congr ?_ ?_
    · funext k
      simp only [s1,Function.update_apply]
      split_ifs <;> simp_all [dec,wraps]
    · simp [wraps]
      ring
  | cons d w'' =>
    cases d with
    | zero => simp at hw'
    | succ d =>
      have hs1 : s1 D = true :: ulist (d :: w'') := by simp [s1,‹D ≠ E›,unary_succ]
      have e : execute (unitTop D) s1 = (some true,s1[D ↦ ulist (d :: w'')]) := by
        simp only [unitTop,execute,hs1,List.head?_cons,List.tail_cons]
      have r3 := refill_runs (D := D) (E := E) (B := B) (T := T) (by assumption) (by assumption)
        (by assumption) (by assumption) (by assumption) (by assumption) b c
        (s := s1[D ↦ ulist (d :: w'')]) (by simp [s1, *]) (by simp [s1, *]) (by simp [s1, *])
      refine (r1.seq ((Runs.yes e Runs.nop).seq r3)).congr ?_ ?_
      · funext k
        simp only [s1,Function.update_apply]
        split_ifs <;> simp_all [dec,wraps,ulist_append]
      · simp [wraps]
        ring

theorem decrement_runs {D E B T F : K} (h : Regs D E B T F) (b : ℕ) (w : List ℕ)
    {s : Store K} (hD : s D = ulist w) (hE : s E = []) (hB : s B = unary (b-1))
    (hT : s T = []) :
    RunsLE (decrement D E B T F) s
      (s[D ↦ ulist (dec b w)][F ↦ (if wraps w then [true] else []) ++ s F])
      (w.length*(2*b+6)+4) :=
  (decrement_exact h b w hD hE hB hT).le (decrementTicks_le b w)

/-- Separate the sweep's loop tests and decrements from the body.
This lets two consumers share the very same transitions between calls. -/
theorem sweep_control_exact {D E B T F : K} (h : Regs D E B T F) {b m : ℕ}
    (hb : 0 < b^m) (G : ℕ → Store K)
    (hD : ∀ j < b^m, G j D = ulist (unrank b m (b^m-1-j)))
    (hDN : G (b^m) D = ulist (unrank b m (b^m-1)))
    (hE : ∀ j ≤ b^m, G j E = []) (hB : ∀ j ≤ b^m, G j B = unary (b-1))
    (hT : ∀ j ≤ b^m, G j T = []) (hF : ∀ j ≤ b^m, G j F = []) :
    ∃ P : ℕ → Store K, P 0 = G 0 ∧
      (∀ i < b^m, execute (running F) (P i) = (some true, G i)) ∧
      (∀ i < b^m, Runs (decrement D E B T F) ((G (i+1))[D ↦ G i D])
        (P (i+1)) (decrementTicks b (unrank b m (b^m-1-i)))) ∧
      execute (running F) (P (b^m)) = (some false, G (b^m)) := by
  have hN : 0 < b^m := hb
  obtain ⟨_,_,_,_,_,_,_,_,_,_⟩ := h
  add_symm_ne
  let P : ℕ → Store K := fun i => (G i)[F ↦ if i < b^m then [] else [true]]
  have hP : ∀ i < b^m, P i = G i := fun i hi => by
    simp only [P,hi,ite_true]
    rw [← hF i hi.le]
    simp
  refine ⟨P, hP 0 hb, ?_, ?_, ?_⟩
  · intro i hi
    rw [hP i hi]
    have := hF i hi.le
    simp [running,execute,this]
  · intro i hi
    have hw := hD i hi
    have r := decrement_exact (D := D) (E := E) (B := B) (T := T) (F := F)
      ⟨by assumption,by assumption,by assumption,by assumption,by assumption,by assumption,
        by assumption,by assumption,by assumption,by assumption⟩ b (unrank b m (b^m-1-i))
      (s := (G (i+1))[D ↦ G i D]) (by simp [hw]) (by simp [*, hE (i+1) hi])
      (by simp [*, hB (i+1) hi]) (by simp [*, hT (i+1) hi])
    refine r.congr ?_ rfl
    have hF1 : G (i+1) F = [] := hF (i+1) hi
    rcases Nat.lt_or_ge (i+1) (b^m) with h1 | h1
    · have e1 : dec b (unrank b m (b^m-1-i)) = unrank b m (b^m-1-(i+1)) := by
        rw [dec_unrank (by omega) (by omega)]
        congr 1
      have e2 : wraps (unrank b m (b^m-1-i)) = false := by
        rw [wraps_unrank (by omega)]
        simp
        omega
      rw [hP (i+1) h1,e1,e2]
      funext k
      simp only [Function.update_apply]
      split_ifs <;> simp_all
    · have hi' : i + 1 = b^m := by omega
      have e0 : b^m-1-i = 0 := by omega
      have e1 : dec b (unrank b m 0) = unrank b m (b^m-1) := dec_unrank_zero' hb
      have e2 : wraps (unrank b m 0) = true := by rw [wraps_unrank hN]; simp
      rw [e0,e1,e2]
      simp only [P,hi',lt_irrefl,ite_false]
      rw [← hDN]
      funext k
      simp only [Function.update_apply]
      split_ifs <;> simp_all
  · simp [running,execute,P,hF (b^m) le_rfl]

theorem sweep_control {D E B T F : K} (h : Regs D E B T F) {b m : ℕ}
    (hb : 0 < b^m) (G : ℕ → Store K)
    (hD : ∀ j < b^m, G j D = ulist (unrank b m (b^m-1-j)))
    (hDN : G (b^m) D = ulist (unrank b m (b^m-1)))
    (hE : ∀ j ≤ b^m, G j E = []) (hB : ∀ j ≤ b^m, G j B = unary (b-1))
    (hT : ∀ j ≤ b^m, G j T = []) (hF : ∀ j ≤ b^m, G j F = []) :
    ∃ P : ℕ → Store K, P 0 = G 0 ∧
      (∀ i < b^m, execute (running F) (P i) = (some true, G i)) ∧
      (∀ i < b^m, RunsLE (decrement D E B T F) ((G (i+1))[D ↦ G i D])
        (P (i+1)) (m*(2*b+6)+4)) ∧
      execute (running F) (P (b^m)) = (some false, G (b^m)) := by
  obtain ⟨P, init, go, step, stop⟩ := sweep_control_exact h hb G hD hDN hE hB hT hF
  refine ⟨P, init, go, fun i hi => (step i hi).le ?_, stop⟩
  simpa only [length_unrank] using decrementTicks_le b (unrank b m (b^m-1-i))

/-- Descending sweep with a separate charge at each rank. -/
def sweepTicks (b m : ℕ) (cost : List ℕ → ℕ) :=
  (∑ j ∈ Finset.range (b^m),
    let w := unrank b m (b^m-1-j)
    cost w + decrementTicks b w + 1) + 1

theorem sweep_exact {D E B T F : K} (h : Regs D E B T F) {p : Flow K} {b m : ℕ} {cost : List ℕ → ℕ}
    (hb : 0 < b^m) (G : ℕ → Store K)
    (hD : ∀ j < b^m, G j D = ulist (unrank b m (b^m-1-j)))
    (hDN : G (b^m) D = ulist (unrank b m (b^m-1)))
    (hE : ∀ j ≤ b^m, G j E = []) (hB : ∀ j ≤ b^m, G j B = unary (b-1))
    (hT : ∀ j ≤ b^m, G j T = []) (hF : ∀ j ≤ b^m, G j F = [])
    (body : ∀ j < b^m, Runs p (G j) ((G (j+1))[D ↦ G j D])
      (cost (unrank b m (b^m-1-j)))) :
    Runs (sweep D E B T F p) (G 0) (G (b^m)) (sweepTicks b m cost) := by
  obtain ⟨P, init, go, decStep, stop⟩ := sweep_control_exact h hb G hD hDN hE hB hT hF
  have loop := Runs.loop_of (c := running F) (p := .seq p (decrement D E B T F)) (b^m) P G
    (fun j =>
      let w := unrank b m (b^m-1-j)
      cost w + decrementTicks b w) go (fun i hi => (body i hi).seq (decStep i hi)) stop
  rw [init] at loop
  exact loop

theorem sweepTicks_le {b m cap : ℕ} {cost : List ℕ → ℕ} (hb : 0 < b^m)
    (le : ∀ w : List ℕ, w.length = m → (∀ d ∈ w, d < b) → cost w ≤ cap) :
    sweepTicks b m cost ≤ b^m*(cap+m*(2*b+6)+5)+1 := by
  unfold sweepTicks
  refine Nat.add_le_add_right ?_ _
  have bound : (∑ _j ∈ Finset.range (b^m), (cap+m*(2*b+6)+5)) =
      b^m*(cap+m*(2*b+6)+5) := by rw [Finset.sum_const,Finset.card_range,smul_eq_mul]
  rw [← bound]
  refine Finset.sum_le_sum fun j _ => ?_
  let w := unrank b m (b^m-1-j)
  have len : w.length = m := length_unrank _ _ _
  have price := le w len (unrank_lt_of_pow hb _)
  have dec := decrementTicks_le b w
  rw [len] at dec
  change cost w + decrementTicks b w + 1 ≤ _
  omega

theorem sweep_runs {D E B T F : K} (h : Regs D E B T F) {p : Flow K} {b m cb : ℕ}
    (hb : 0 < b^m) (G : ℕ → Store K)
    (hD : ∀ j < b^m, G j D = ulist (unrank b m (b^m-1-j)))
    (hDN : G (b^m) D = ulist (unrank b m (b^m-1)))
    (hE : ∀ j ≤ b^m, G j E = []) (hB : ∀ j ≤ b^m, G j B = unary (b-1))
    (hT : ∀ j ≤ b^m, G j T = []) (hF : ∀ j ≤ b^m, G j F = [])
    (body : ∀ j < b^m, RunsLE p (G j) ((G (j+1))[D ↦ G j D]) cb) :
    RunsLE (sweep D E B T F p) (G 0) (G (b^m)) (b^m*(cb+m*(2*b+6)+5)+1) := by
  obtain ⟨P, init, go, decStep, stop⟩ := sweep_control h hb G hD hDN hE hB hT hF
  have loop := RunsLE.loop_of (c := running F) (p := .seq p (decrement D E B T F)) (b^m) P G
    (cb + (m*(2*b+6)+4)) go (fun i hi => (body i hi).seq (decStep i hi)) stop
  refine loop.congr init rfl ?_
  ring_nf
  omega

theorem start_runs {D E B T F M : K} (h : Regs D E B T F) (hME : M ≠ E) (hMT : M ≠ T) {b : ℕ} (hb : 0 < b) (m : ℕ) {s : Store K} (hM : s M = unary m)
    (hE : s E = []) (hB : s B = unary (b-1)) (hT : s T = []) :
    Runs (start D E B T M) s (s[D ↦ ulist (unrank b m (b^m-1)) ++ s D])
      (2*m+2+(m*(2*(b-1)+4)+1)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_⟩ := h
  add_symm_ne
  have r1 := copyAll_runs hME hMT (by assumption) (s := s) hT
  have r2 := refill_runs (D := D) (E := E) (B := B) (T := T) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) (by assumption) b m
    (s := s[E ↦ (s M).reverse ++ s E]) (by simp [hM,hE]) (by simp [*]) (by simp [*])
  refine (r1.seq r2).congr ?_ (by simp [hM])
  rw [unrank_last hb]
  funext k
  simp only [Function.update_apply]
  split_ifs <;> simp_all

end HasseCounting.Stack.Odometer
