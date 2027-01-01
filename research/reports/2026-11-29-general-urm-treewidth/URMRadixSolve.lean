import URMRadixDigits

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix
open URMChoice URMTreewidth Finset

abbrev Word (m : ℕ) := ZMod (modulus m)

noncomputable def specialize (m : ℕ) : Poly →+* Word m :=
  (Int.castRingHom (Word m)).comp (Polynomial.evalRingHom (base m : ℤ))

theorem at_X (m : ℕ) : specialize m Polynomial.X = (base m : Word m) := by
  change ((Polynomial.eval (base m : ℤ) (Polynomial.X : Poly) : ℤ) : Word m) = _
  rw [Polynomial.eval_X,Int.cast_natCast]

theorem word_bound (m : ℕ) (v : Word m) : v.val < 2^((m+1)*(m+1)) := by
  letI : NeZero (modulus m) := ⟨(pow_pos (positive m) (m+1)).ne'⟩
  rw [← bits]
  exact ZMod.val_lt v

variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {td : NiceTD V} {a : Input V} {t : ℕ}

/-- A bounded ring argument to the existing numbered evaluator.
There are no polynomial operations in this definition. -/
def packed (a : Input V) (t : ℕ) (td : NiceTD V) :=
  solve (base td.introEdges.card : Word td.introEdges.card) (instructions a t td)

theorem packed_eq (a : Input V) (t : ℕ) (td : NiceTD V) :
    packed a t td = (solve (Polynomial.X : Poly) (instructions a t td)).map
      (changeValue (specialize td.introEdges.card)) := by
  rw [packed,← at_X,change_solve]

theorem root_value (h : td.RootValid G t) (a : Input V) (w : ℤ) :
    (specialize td.introEdges.card (polynomialAt td G a w)).val =
      mass (base td.introEdges.card) (uniqueAt G a w) := by
  let m := td.introEdges.card
  have eq : specialize m (polynomialAt td G a w) =
      (mass (base m) (uniqueAt G a w) : Word m) := by
    simp only [polynomial_eq h,map_sum,map_pow,at_X,mass,Nat.cast_sum,Nat.cast_pow]
  letI : NeZero (modulus m) := ⟨(pow_pos (positive m) (m+1)).ne'⟩
  obtain ⟨small,size⟩ := family h a w
  rw [eq]
  exact ZMod.val_natCast_of_lt (fits small size)

/-- No lower bound on a nonzero intermediate mass is needed. Even
arbitrary wraparound preserves the weight and all root fields. -/
theorem histogram (h : td.RootValid G t) (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet) :
    (packed a t td = none ↔ ∀ w, ¬ (uniqueAt G a w).Nonempty) ∧
    ∀ v, packed a t td = some v →
      (uniqueAt G a v.1).Nonempty ∧ (∀ w, (uniqueAt G a w).Nonempty → w ≤ v.1) ∧
      ∀ i, v.2.val / (base td.introEdges.card)^i % base td.introEdges.card =
        ((uniqueAt G a v.1).filter (fun M => M.card = i)).card := by
  obtain ⟨absent,found⟩ := solve_histogram h req
  constructor
  · rw [packed_eq,← absent]
    cases solve (Polynomial.X : Poly) (instructions a t td) <;> simp
  intro v hv
  rw [packed_eq] at hv
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp hv
  obtain ⟨hit,bound,coeff⟩ := found p hp
  have eq : p.2 = polynomialAt td G a p.1 :=
    Polynomial.ext (fun i => (coeff i).trans (polynomial_coeff h a _ i).symm)
  refine ⟨hit,bound,fun i => ?_⟩
  change (specialize td.introEdges.card p.2).val / _ % _ = _
  rw [eq,root_value h]
  exact digit (family h a _).1 i

end URMForestLift.Reduction.Summary.Bits.Program.Radix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.at_X
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.word_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.packed_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.root_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.histogram
