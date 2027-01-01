import MathProofs.Erdos151.RamseySixSpareRows
import MathProofs.Erdos151.RamseyOutsideIncidence

/-! Four vertices carrying one unit each would be independent, with too
few contacts outside the triples and the blanks with no free place. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks.Spare42
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

theorem Data.isolated (p : Data A L) :
    ∃ x ∈ triples L, ∀ y, 0 < spare A L y → A.Adj x y := by
  obtain ⟨x,i,no⟩ : ∃ x ∈ triples L, ¬ (neighborsIn A (triples L) x).Nonempty := by
    by_contra! hit
    have one (z) (j : z ∈ triples L) := le_antisymm (triple_limit p.base z j)
      (card_pos.mpr (hit z j))
    obtain ⟨_,even⟩ := mass_even A (triples L)
    rw [mass,sum_congr rfl one,sum_const,smul_eq_mul,p.seven.size] at even
    omega
  refine ⟨x,i,?_⟩
  intro y pay
  by_contra miss
  obtain ⟨z,u,e,_⟩ := p.partner pay i (fun a => miss a.symm)
  exact no ⟨z,mem_neighbors.mpr ⟨(mem_neighbors.mp u).1,e⟩⟩

theorem separate (A : SimpleGraph Point) (L : Point → Label) :
    Disjoint (triples L) (closedSet A L) := by
  apply disjoint_left.mpr
  intro x i j
  have := mem_triple.mp i
  have zero : (L x).card = 0 := (mem_filter.mp (mem_sdiff.mp j).1).2
  omega

private theorem outside_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S U I : Finset V} (h : Thin G S 8) (sub : U ⊆ S) (inc : I ⊆ U)
    (ind : Independent G I) (four : I.card = 4) :
    S.card - U.card + links G I U < 14 + links G I S := by
  have cap := h.outside_incidence (by decide) sub inc ind
  rw [card_sdiff_of_subset sub,four] at cap
  change S.card - U.card < 14 + links G I (S \ U) at cap
  have part := links_split (G := G) (U := I) (show Disjoint (S \ U) U from sdiff_disjoint)
  rw [sdiff_union_of_subset sub] at part
  omega

theorem Data.large (p : Data A L) : ∃ y, 2 ≤ spare A L y := by
  by_contra! small
  let S := univ.filter fun y => 0 < spare A L y
  let O := closedSet A L
  let U := S ∪ (triples L ∪ O)
  have eq (y) (_ : y ∈ univ) : spare A L y = if y ∈ S then 1 else 0 := by
    have := small y
    simp only [S,mem_filter,mem_univ,true_and]
    split <;> omega
  have size := p.seven.budget
  rw [sum_congr rfl eq,← card_filter,filter_mem_eq_inter,univ_inter] at size
  have paid (y) (j : y ∈ S) : 0 < spare A L y := (mem_filter.mp j).2
  obtain ⟨x,_,adj⟩ := p.isolated
  have ind : Independent A S := (neighbors_independent p.base.thin.tf (mem_univ x)).subset
    (fun y j => mem_neighbors.mpr ⟨mem_univ _,adj y (paid y j)⟩)
  have cap := outside_four p.base.thin (subset_univ U)
    (show S ⊆ U from subset_union_left) ind size
  rw [card_univ,Fintype.card_fin] at cap
  have high := sum_le_sum (s := S) fun y j =>
    show (neighborsIn A univ y).card ≤ 7 by have := (p.low (paid y j)).2; have := paid y j; omega
  have left := sum_le_sum (s := S) fun y j => p.sees_four (paid y j)
  rw [sum_const,smul_eq_mul,size] at high left
  change links A S univ ≤ 4 * 7 at high
  change 4 * 4 ≤ links A S (triples L) at left
  have two (y) (j : y ∈ O) : 2 ≤ (neighborsIn A S y).card := by
    have same : (neighborsIn A univ y).filter (· ∈ S) = neighborsIn A S y := by
      ext z
      rw [mem_filter,mem_neighbors,mem_neighbors]
      simp only [mem_univ,true_and,and_comm]
    have t := p.need (x := y) j
    rw [sum_congr rfl (fun z _ => eq z (mem_univ _)),← card_filter,same] at t
    exact t
  have right := sum_le_sum two
  rw [sum_const,smul_eq_mul] at right
  change O.card * 2 ≤ links A O S at right
  rw [links_flip] at right
  have inc := links_mono (G := A) (U := S) (show triples L ∪ O ⊆ U from subset_union_right)
  rw [links_flip A U S,links_flip A _ S,links_split (separate A L)] at inc
  have num : U.card ≤ S.card + ((triples L).card + O.card) :=
    (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
  have : 4 ≤ O.card := p.four
  have := p.seven.size
  omega

end Erdos151.MarkSums.SixBlanks.Spare42
