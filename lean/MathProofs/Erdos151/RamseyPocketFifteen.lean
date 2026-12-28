import MathProofs.Erdos151.RamseyPocketGapTest
import MathProofs.Erdos151.RamseyFloor127

/-! An independent seven among the 22 outsiders at 80 edges
requires at least 23 contacts with the remaining fifteen. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Frozen

variable {A : SimpleGraph (Fin 34)} {B I : Finset (Fin 34)} {z : Fin 34}

def others (A : SimpleGraph (Fin 34)) (B : Finset (Fin 34)) (z : Fin 34) :=
  dual A univ z \ B.erase z

theorem PairShape.centers (p : PairShape A B z) :
    (others A B z).card = 22 ∧ mass A (dual A univ z) = mass A (others A B z) + 56 := by
  have sub : B.erase z ⊆ dual A univ z := fun _ i =>
    mem_dual.mpr ⟨mem_univ _,(mem_erase.mp i).1,p.ind p.root (mem_erase.mp i).2⟩
  have n : (B.erase z).card = 4 := by rw [card_erase_of_mem p.root,p.five]
  have dis : Disjoint (others A B z) (B.erase z) := sdiff_disjoint
  have eq : others A B z ∪ B.erase z = dual A univ z := sdiff_union_of_subset sub
  have ind := p.ind.subset (erase_subset z B)
  have a := links_join (G := A) dis
  rw [eq,← links_self A (B.erase z),links_independent ind] at a
  have b := links_split (G := A) (U := B.erase z) dis
  rw [eq,links_independent ind,links_flip A (B.erase z) (others A B z)] at b
  have c : links A (B.erase z) (dual A univ z) = 28 := by
    rw [links,sum_congr (s₁ := B.erase z) rfl (fun y i => (p.cut.2.2 y i).1),
      sum_const,smul_eq_mul,n]
  exact ⟨by rw [others,card_sdiff_of_subset sub,p.cut.2.1,n],by omega⟩

theorem PairShape.fifteen (p : PairShape A B z)
    (e : mass A (dual A univ z) = 160) (s : I ⊆ others A B z)
    (ind : Independent A I) (n : I.card = 7) :
    let D := others A B z \ I
    D.card = 15 ∧ 23 ≤ links A D I ∧ mass A D ≤ 58 := by
  let D := others A B z \ I
  obtain ⟨size,cost⟩ := p.centers
  have d : D.card = 15 := by
    unfold D
    rw [card_sdiff_of_subset s,size,n]
  have dis : Disjoint D I := sdiff_disjoint
  have eq : D ∪ I = others A B z := sdiff_union_of_subset s
  have sub : D ∪ I ⊆ dual A univ z := by rw [eq]; exact sdiff_subset
  have need := ((p.thin.away (mem_univ z)).restrict sub).into_maximum n ind dis
  change 2 * D.card ≤ links A D I + 7 at need
  have a := links_join (G := A) dis
  rw [eq,← links_self A I,links_independent ind] at a
  exact ⟨d,by omega,by omega⟩

end Erdos151.Frozen
