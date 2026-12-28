import MathProofs.DyadicRank.StoredDagIntersections

/-! A lower bound on the generated code itself. Distinct ordered
endpoint products have distinct syntax and cannot be interned together. -/
noncomputable section
namespace DyadicRank.StoredDag
open Finset Tape
open Tape.Formula (collect)
open Sieve.Pinned (eligible circuit pairFormula)
open scoped Classical
variable {I V : Type} {n : ℕ}

theorem keys_collect (f : V → Formula I) (xs : List V) {j : V} (h : j ∈ xs) :
    keys (f j) ⊆ keys (collect f xs) := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [collect,keys]
    rcases List.mem_cons.mp h with rfl | h
    · exact fun _ he => mem_insert_of_mem (mem_union_right _ he)
    · exact fun _ he => mem_insert_of_mem (mem_union_left _ (ih h he))

def productKey (p : ℕ) (t : Fin n × Fin n) : Formula (StoredJet.Site n p) :=
  .node true (.leaf (.inl false,t.1)) (.leaf (.inl true,t.2))

theorem injective (n p : ℕ) : Function.Injective (productKey (n := n) p) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simpa [productKey] using h

theorem pair_floor (N : Fin n → List (Fin n)) (p : ℕ) :
    (eligible N p).card ≤ (program (circuit N p)).code.length := by
  have h : (eligible N p).image (productKey p) ⊆ keys (circuit N p) := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    apply keys_collect (pairFormula N p) (eligible N p).toList (mem_toList.mpr ht)
    rw [pairFormula,keys]
    exact mem_insert_of_mem (mem_union_left _ (mem_insert_self _ _))
  have he := card_le_card h
  rw [card_image_of_injective _ (injective n p)] at he
  change _ ≤ (compile (circuit N p)).length
  rw [compile_length]
  exact he.trans (Nat.le_add_right _ _)

end DyadicRank.StoredDag
