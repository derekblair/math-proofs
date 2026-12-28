import MathProofs.DyadicRank.StoredDagBudget

/-! One middle-role calculation for each distinct eligible intersection,
even if no two source rows or target columns are equal. The remaining
three instructions per pair are two products and an accumulation. -/
noncomputable section
namespace DyadicRank.StoredDag
open Finset Tape
open Tape.Formula (inject gather factor size_inject)
open Sieve.Pinned (allowed eligible circuit middleInputs pairFormula)
open scoped Classical
variable {n p : ℕ}

def sets (N : Fin n → List (Fin n)) (p : ℕ) :=
  (eligible N p).image fun t => allowed N t.1 t.2

def mass (N : Fin n → List (Fin n)) (p : ℕ) := ∑ s ∈ sets N p, (s.card+1)

def pool (N : Fin n → List (Fin n)) (p : ℕ) :=
  (sets N p).biUnion fun s => keys (inject s p (middleInputs n p))

theorem pool_le (N : Fin n → List (Fin n)) (p : ℕ) :
    (pool N p).card ≤ mass N p * factor p 2 := by
  rw [pool,mass,sum_mul]
  refine card_biUnion_le.trans (sum_le_sum fun s _ => ?_)
  exact (keys_le _).trans (size_inject s p 2 (middleInputs n p) (fun _ _ => le_rfl))

def outer (N : Fin n → List (Fin n)) (p : ℕ) (t : Fin n × Fin n) :=
  ({pairFormula N p t, Formula.node true (.leaf (.inl false,t.1)) (.leaf (.inl true,t.2))} :
    Finset (Formula (StoredJet.Site n p)))

theorem cover (N : Fin n → List (Fin n)) (p : ℕ) (t : Fin n × Fin n) (h : t ∈ eligible N p) :
    keys (pairFormula N p t) ⊆ pool N p ∪ outer N p t := by
  have hs : allowed N t.1 t.2 ∈ sets N p := mem_image_of_mem _ h
  intro u hu
  rw [pairFormula,keys] at hu
  rcases mem_insert.mp hu with he | hi
  · exact mem_union_right _ (mem_insert.mpr (Or.inl he))
  rcases mem_union.mp hi with he | hi
  · simp only [keys,union_empty,mem_insert,notMem_empty,or_false] at he
    exact mem_union_right _ (mem_insert.mpr (Or.inr (mem_singleton.mpr he)))
  · exact mem_union_left _ (mem_biUnion.mpr ⟨_,hs,hi⟩)

def budget (N : Fin n → List (Fin n)) (p : ℕ) :=
  3 + (eligible N p).card*3 + mass N p*factor p 2

theorem length_le (N : Fin n → List (Fin n)) (p : ℕ) :
    (program (circuit N p)).code.length ≤ budget N p := by
  have hd (t : Fin n × Fin n) : (outer N p t).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  have hc := collect_le (pool N p) (pairFormula N p) (outer N p) 2 (eligible N p).toList
    (fun j h => cover N p j (mem_toList.mp h)) (fun j _ => hd j)
  rw [length_toList] at hc
  have ht : (keys (circuit N p)).card ≤ (pool N p ∪ keys (circuit N p)).card :=
    card_le_card (fun _ h => mem_union_right _ h)
  have he := ht.trans hc
  have hp := pool_le N p
  change (compile (circuit N p)).length ≤ _
  rw [compile_length,budget]
  omega

end DyadicRank.StoredDag
