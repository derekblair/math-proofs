import MathProofs.Erdos151.RamseyPocketSumOrder

/-! A cut needs 76 edges plus all edges on the six pair vertices.
The smallest triple gap is at most one through 79 edges and at
most two in the special 80-edge search. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen Frozen.PocketSum

structure PocketBudget (A : SimpleGraph (Fin 34)) (B : Finset (Fin 34)) (z : Fin 34) : Prop where
  lower : 152 + mass A (pairVertices A B z) ≤ mass A (dual A univ z)
  total : 152 + mass A (pairVertices A B z) + (∑ a ∈ B.erase z, gap A B z a) =
    mass A (dual A univ z)
  each : ∀ a ∈ B.erase z, 152 + mass A (pairVertices A B z) + gap A B z a ≤
    mass A (dual A univ z)
  least : ∃ a ∈ B.erase z, 152 + mass A (pairVertices A B z) + 4 * gap A B z a ≤
    mass A (dual A univ z)

theorem Frozen.PairShape.pocket_budget {A : SimpleGraph (Fin 34)} {B : Finset (Fin 34)}
    {z : Fin 34} (p : PairShape A B z) : PocketBudget A B z := by
  have eq := p.gap_sum
  refine ⟨by omega,eq,?_,?_⟩
  · intro a i
    have := single_le_sum (f := gap A B z) (fun _ _ => Nat.zero_le _) i
    omega
  have four : (B.erase z).card = 4 := by rw [card_erase_of_mem p.root,p.five]
  obtain ⟨a,i,small⟩ := exists_min_image (B.erase z) (gap A B z) (card_pos.mp (by omega))
  have bound := sum_le_sum small
  rw [sum_const,smul_eq_mul,four] at bound
  exact ⟨a,i,by omega⟩

def PocketSumTest : Prop :=
  ∀ {G : SimpleGraph (Fin 34)} {B : Finset (Fin 34)} {z : Fin 34},
    PairShape G B z → 254 ≤ mass G univ → PocketBudget G B z → OrderedGaps G B z →
    (∀ K ⊆ B.erase z, K.card = 3 → 48 ≤ mass G (K.biUnion (pocket G B)) +
      4*links G (pairsWithin G B z K) (K.biUnion (pocket G B))) →
    (mass G (dual G univ z) ≤ 158 ∨
      (mass G (dual G univ z) = 160 ∧ ∃ I ⊆ others G B z,
        Independent G I ∧ I.card = 7 ∧ pairVertices G B z ⊆ I ∧
        let D := others G B z \ I
        D.card = 15 ∧ 23 ≤ links G D I ∧ mass G D ≤ 58 ∧ 17 ≤ links G (pairVertices G B z) D)) →
    False

theorem PocketSumTest.reduce (test : PocketSumTest) : PocketTest127 := by
  intro G B z p full _ gaps small
  have cap : mass G (dual G univ z) ≤ 160 := by
    rcases small with low|high
    · omega
    exact high.1.le
  exact test p full p.pocket_budget (p.ordered_gaps cap) gaps small

end Erdos151
