import MathProofs.HasseJump.BagIncidence
import MathProofs.HasseJump.Relabel

/-! # Coding the incidence query as a height-two order -/

namespace HasseJump.Frontier.Exact.Incidence
open HasseTreedepth Param
open scoped Classical
noncomputable section

variable {n : ℕ} (G : Fin n → Fin n → Prop)

def number (n : ℕ) : Fin (n+n*n) ≃ Points (Fin n) :=
  (Fintype.equivFinOfCardEq (show Fintype.card (Points (Fin n)) = n+n*n by
    simp [Points,Fintype.card_sum,Fintype.card_prod])).symm

def matrix : PosetCode :=
  ⟨n+n*n,fun x y => decide (lt G (number n x) (number n y))⟩

theorem read (x y : Fin (n+n*n)) :
    (matrix G).rel x y ↔ lt G (number n x) (number n y) :=
  decide_eq_true_iff

def query : Poset :=
  ⟨matrix G,PosetCode.isPoset_of_equiv (P := matrix G) (lt := lt G) (number n) (read G)⟩

theorem size : (query G).code.N = n+n*n := rfl

theorem short : (query G).code.height ≤ 2 :=
  PosetCode.height_le_of_equiv (P := matrix G) (lt := lt G) (number n) (read G) (height G)

theorem query_iff {k : ℕ} (room : 2 ≤ k) :
    TreewidthLE (HasseAdj (query G).code.rel) k ↔ TreewidthLE G k := by
  rw [← iff_width G room]
  have eq (x y) : HasseAdj (query G).code.rel x y ↔
      HasseAdj (lt G) (number n x) (number n y) :=
    or_congr (covers_comap (lt := lt G) (lt' := (matrix G).rel) (number n) (read G)) (covers_comap (lt := lt G) (lt' := (matrix G).rel) (number n) (read G))
  constructor
  · intro h
    refine treewidthLE_comap (number n).symm ?_ h
    intro x y e
    apply (eq _ _).mpr
    simpa only [Equiv.apply_symm_apply] using e
  · exact treewidthLE_comap (number n) (fun x y => (eq x y).mp)

end
end HasseJump.Frontier.Exact.Incidence
