import URMRecurrence

namespace URMChoice
variable {K R : Type} [CommRing R]

def Reaches (w : ℤ) (o : Option (Value R)) := ∃ v, o = some v ∧ w ≤ v.1

def coefficient (w : ℤ) (o : Option (Value R)) : R := o.elim 0 (fun v => atWeight v w)

theorem reaches_plus (w : ℤ) (a b : Option (Value R)) :
    Reaches w (plus a b) ↔ Reaches w a ∨ Reaches w b := by
  cases a <;> cases b <;> simp [Reaches,plus,best,le_max_iff]

theorem coefficient_plus (w : ℤ) (a b : Option (Value R))
    (h : ¬Reaches (w+1) (plus a b)) :
    coefficient w (plus a b) = coefficient w a + coefficient w b := by
  rw [reaches_plus] at h
  cases a with
  | none => simp [plus,coefficient]
  | some x =>
    cases b with
    | none => simp [plus,coefficient]
    | some y =>
      simp [Reaches] at h
      exact at_best x y w (by omega) (by omega)

variable [DecidableEq K] (k : K)

def probe (j : K) : Option (Value R) := if j = k then some (0,1) else none

theorem eval_cons (j : K) (x : Value R) (xs : Rows K R) :
    eval (probe k) ((j,x)::xs) =
      plus (if j = k then some x else none) (eval (probe k) xs) := by
  by_cases h : j = k <;> simp [eval,scale,probe,h,times]

theorem reaches_eval (w : ℤ) (xs : Rows K R) :
    Reaches w (eval (probe k) xs) ↔ ∃ x ∈ xs, x.1 = k ∧ w ≤ x.2.1 := by
  induction xs with
  | nil => simp [Reaches,eval]
  | cons y ys ih =>
    obtain ⟨j,x⟩ := y
    rw [eval_cons,reaches_plus,ih]
    by_cases h : j = k <;> simp [Reaches,h]

theorem coefficient_eval (w : ℤ) (xs : Rows K R)
    (h : ¬Reaches (w+1) (eval (probe k) xs)) :
    coefficient w (eval (probe k) xs) =
      (xs.map fun x => if x.1 = k then atWeight x.2 w else 0).sum := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨j,x⟩ := y
    rw [eval_cons] at h ⊢
    rw [coefficient_plus _ _ _ h,ih (not_or.mp ((not_congr (reaches_plus ..)).mp h)).2]
    by_cases eq : j = k <;> simp [eq,coefficient]

/-- Use one equality instance for both the table and the final test.
No knowledge of the compiler, the key shape or the row order is needed. -/
def rootResult (t : Plan K R) : Option (Value R) :=
  eval (probe k) (table t)

/-- Absence is equivalent to an empty history fiber. A present result
attains the maximum and sums all signs at that weight, even if zero. -/
theorem history_readout (xs : Rows K R) :
    let ans := eval (probe k) xs
    (ans = none ↔ k ∉ xs.map Prod.fst) ∧
    ∀ v, ans = some v →
      (∃ x ∈ xs, x.1 = k ∧ x.2.1 = v.1) ∧
      (∀ x ∈ xs, x.1 = k → x.2.1 ≤ v.1) ∧
      v.2 = (xs.map fun x => if x.1 = k then atWeight x.2 v.1 else 0).sum := by
  dsimp only
  constructor
  · constructor
    · intro h hk
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp hk
      obtain ⟨_,e,_⟩ := (reaches_eval k x.2.1 xs).mpr ⟨x,hx,eq,le_rfl⟩
      rw [h] at e
      contradiction
    · intro h
      cases e : eval (probe k) xs with
      | none => rfl
      | some v =>
        obtain ⟨x,hx,eq,_⟩ := (reaches_eval k v.1 xs).mp ⟨v,e,le_rfl⟩
        exact (h (List.mem_map.mpr ⟨x,hx,eq⟩)).elim
  · intro v hv
    have stop : ¬Reaches (v.1+1) (eval (probe k) xs) := by
      simp [hv,Reaches]
    have upper : ∀ x ∈ xs, x.1 = k → x.2.1 ≤ v.1 := by
      intro x hx eq
      by_contra! gt
      exact stop ((reaches_eval k _ xs).mpr ⟨x,hx,eq,by omega⟩)
    obtain ⟨x,hx,eq,le⟩ := (reaches_eval k v.1 xs).mp ⟨v,hv,le_rfl⟩
    refine ⟨⟨x,hx,eq,le_antisymm (upper x hx eq) le⟩,upper,?_⟩
    simpa [hv,coefficient,atWeight] using coefficient_eval k v.1 xs stop

/-- The table enters only through the evaluation identity. -/
theorem readout (t : Plan K R) :
    let ans := rootResult k t
    (ans = none ↔ k ∉ (histories t).map Prod.fst) ∧
    ∀ v, ans = some v →
      (∃ x ∈ histories t, x.1 = k ∧ x.2.1 = v.1) ∧
      (∀ x ∈ histories t, x.1 = k → x.2.1 ≤ v.1) ∧
      v.2 = ((histories t).map fun x => if x.1 = k then atWeight x.2 v.1 else 0).sum := by
  dsimp only [rootResult]
  rw [table_exact]
  exact history_readout k (histories t)

end URMChoice
#print axioms URMChoice.reaches_plus
#print axioms URMChoice.coefficient_plus
#print axioms URMChoice.eval_cons
#print axioms URMChoice.reaches_eval
#print axioms URMChoice.coefficient_eval
#print axioms URMChoice.rootResult
#print axioms URMChoice.history_readout
#print axioms URMChoice.readout
