import MathProofs.Erdos151.RamseyContact97
import MathProofs.Erdos151.RamseyPocket91Test

/-! A further restriction at the special 80-edge cut. Keep the original
test unchanged so either version can be used. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen Frozen.PocketSum

def Pocket97 (m : ℕ) : Prop :=
  ∀ {G : SimpleGraph (Fin 34)} {B : Finset (Fin 34)} {z : Fin 34},
    PairShape G B z → m ≤ mass G univ → PocketBudget G B z → OrderedGaps G B z →
    OutsideSevens G B z →
    (∀ K ⊆ B.erase z, K.card = 3 → 48 ≤ mass G (K.biUnion (pocket G B)) +
      4*links G (pairsWithin G B z K) (K.biUnion (pocket G B))) →
    (mass G (dual G univ z) ≤ 158 ∨
      (mass G (dual G univ z) = 160 ∧ ∃ I ⊆ others G B z,
        Independent G I ∧ I.card = 7 ∧ pairVertices G B z ⊆ I ∧
        let D := others G B z \ I
        D.card = 15 ∧ 23 ≤ links G D I ∧ mass G D ≤ 58 ∧
        (19 ≤ links G (pairVertices G B z) D ∨
         (links G (pairVertices G B z) D = 18 ∧
          ∃ x ∈ I \ pairVertices G B z, Contact97.Pattern G D (pairVertices G B z) x)))) →
    False

theorem Pocket97.reduce {m : ℕ} (test : Pocket97 m) : PocketContactTest m := by
  intro G B z p total budget order sevens gaps cut
  apply test p total budget order sevens gaps
  rcases cut with low|⟨e,I,s,free,n,pairs,size,need,cap,cost⟩
  · exact .inl low
  refine .inr ⟨e,I,s,free,n,pairs,size,need,cap,?_⟩
  exact Contact97.sharpen (S := others G B z) (P := pairVertices G B z) (I := I)
    ((p.thin.away (mem_univ z)).restrict sdiff_subset)
    (fun _ i => p.outside_degree i) p.count s free n pairs size cost

end Erdos151
