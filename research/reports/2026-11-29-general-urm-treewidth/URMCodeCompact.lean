import URMCodeStream

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
variable {I : Type} (S : Finset I)

/-- Restore membership proofs after a transfer. No membership search
or second run of the admission circuit is involved. -/
def certify : (xs : List I) → (∀ x ∈ xs, x ∈ S) → List ↥S
  | [], _ => []
  | x::xs, ok =>
    ⟨x,ok x (by simp)⟩ :: certify xs (fun y hy => ok y (List.mem_cons_of_mem x hy))

theorem certify_map (xs : List ↥S) (ok : ∀ x ∈ xs.map Subtype.val, x ∈ S) :
    certify S (xs.map Subtype.val) ok = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail : ∀ y ∈ xs.map Subtype.val, y ∈ S :=
      fun y hy => ok y (List.mem_cons_of_mem x.val hy)
    exact congrArg (List.cons x) (ih tail)

def certified (xs : List ↥S) (r : List I × ℕ) (eq : r.1 = xs.map Subtype.val) :=
  (certify S r.1 (by
    rw [eq]
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact y.property),r.2)

theorem certified_eq (xs : List ↥S) (r : List I × ℕ) (eq : r.1 = xs.map Subtype.val) :
    certified S xs r eq = (xs,r.2) := by
  obtain ⟨ys,n⟩ := r
  change ys = xs.map Subtype.val at eq
  subst ys
  unfold certified
  rw [certify_map]

variable {b q d : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Fin b → Bool) (f : Fin q ≃ E) (A : Finset (Code (Pins a E)))

/-- A second, variable-length stream carries just the admitted positions
in order. Its terminator is required even when the list is empty. -/
def compact (fit : Fintype.card (Pins a E) < 2^d) (xs : List ↥A) :=
  let cs := xs.map Subtype.val
  let r := ship a f (cs.map (encodeStrip d (layout a f)))
  certified A xs r (congrArg Prod.fst (ship_eq a f fit cs))

theorem compact_eq (fit : Fintype.card (Pins a E) < 2^d) (xs : List ↥A) :
    compact a f A fit xs = (xs,2*streamSize (b+q) d xs.length) := by
  simp only [compact,certified_eq,ship_eq a f fit,List.length_map]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.certify_map
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.certified_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.compact_eq
