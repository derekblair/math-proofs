import URMRoutingWalk

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
open Finset URMUnrank
variable {V : Type} [DecidableEq V] {E : Finset (Sym2 V)}
    {p : Probe E.card} {c : Finset (Sym2 V) → Finset (Sym2 V) → ℕ}
    {f : Fin E.card ≃ ↥E}

theorem flag_insert (f : Fin E.card ≃ ↥E) (i : Fin E.card) (Q : Finset (Sym2 V)) :
    patchBit i true (flags f Q) = flags f (insert (f i).val Q) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flags,patchBit]
  · have ne : (f j).val ≠ (f i).val := fun e => h (f.injective (Subtype.ext e))
    simp [flags,patchBit,h,ne]

theorem flag_erase (f : Fin E.card ≃ ↥E) (i : Fin E.card) (D : Finset (Sym2 V)) :
    patchBit i false (flags f D) = flags f (D.erase (f i).val) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flags,patchBit]
  · have ne : (f j).val ≠ (f i).val := fun e => h (f.injective (Subtype.ext e))
    simp [flags,patchBit,h,ne]

def names (f : Fin E.card ≃ ↥E) (es : List (Fin E.card)) :=
  es.map (fun i => (f i).val)

/-- No validity assumption on the input index is needed to simulate
the recursion. The carry supplies exactly its branch predicate. -/
theorem descend_spec (ok : Represents f p c) (es : List (Fin E.card))
    (Q D : Finset (Sym2 V)) (sub : Q ⊆ E) (x : Bus (E.card+1)) :
    (descend p es (flags f Q) (flags f D) x).value =
      flags f (unrank c (names f es) Q D (number (E.card+1) x)) := by
  induction es generalizing Q D x with
  | nil => rfl
  | cons i tail ih =>
    have step : names f (i::tail) = (f i).val :: names f tail := rfl
    simp only [step,unrank]
    have count := ok Q (D.erase (f i).val) sub
    rcases balance_cases x (p (flags f Q) (flags f (D.erase (f i).val))).value with
      ⟨lt,take,idx⟩|⟨le,take,idx⟩
    · rw [count] at lt
      rw [if_pos lt]
      simp only [descend,flag_erase,take,turn_no,ih Q (D.erase (f i).val) sub,idx]
    · rw [count] at le idx
      rw [if_neg (not_lt.mpr le)]
      have yes : insert (f i).val Q ⊆ E := insert_subset_iff.mpr ⟨(f i).property,sub⟩
      simp only [descend,flag_erase,take,turn_yes,flag_insert,ih _ D yes,idx]

/-- The suffix rank fits whenever the whole rank fits. This argument
uses nonnegativity and does not assume a new bound at every step. -/
theorem ascend_spec (ok : Represents f p c) (es : List (Fin E.card))
    (Q D : Finset (Sym2 V)) (sub : Q ⊆ E) (M : Finset (Sym2 V))
    (fit : indexOf c (names f es) Q D M < 2^(E.card+1)) :
    number (E.card+1) (ascend p es (flags f Q) (flags f D) (flags f M)).value =
      indexOf c (names f es) Q D M := by
  induction es generalizing Q D with
  | nil => exact number_zero _
  | cons i tail ih =>
    have step : names f (i::tail) = (f i).val :: names f tail := rfl
    rw [step,indexOf] at fit ⊢
    have count := ok Q (D.erase (f i).val) sub
    by_cases h : (f i).val ∈ M
    · rw [if_pos h] at fit ⊢
      have take : flags f M i = true := decide_eq_true h
      have yes : insert (f i).val Q ⊆ E := insert_subset_iff.mpr ⟨(f i).property,sub⟩
      have rest := ih _ D yes (by omega)
      simp only [ascend,flag_erase,take,turn_yes,flag_insert]
      rw [offset_value]
      · rw [rest,count,show bit true = 1 from rfl,one_mul]
      · rw [rest,count,show bit true = 1 from rfl,one_mul]
        exact fit
    · rw [if_neg h] at fit ⊢
      have take : flags f M i = false := decide_eq_false h
      have rest := ih Q _ sub fit
      simp only [ascend,flag_erase,take,turn_no]
      rw [offset_value]
      · rw [rest,show bit false = 0 from rfl,zero_mul,zero_add]
      · rw [rest,show bit false = 0 from rfl,zero_mul,zero_add]
        exact fit

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.flag_insert
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.flag_erase
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.descend_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.ascend_spec
