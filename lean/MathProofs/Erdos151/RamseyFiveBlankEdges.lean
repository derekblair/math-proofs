import MathProofs.Erdos151.RamseyBlankDeficit

/-! A private group of four cannot accompany a complete bipartite
graph on five blanks. Every independent part needs at least its
own size in distinct contacts with the group. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {D P : Finset Point}

private theorem cut_contacts (h : Thin A (D ∪ P) 4) (sep : Disjoint D P)
    (free : Independent A P) {B : Finset Point} (sub : B ⊆ D) (ind : Independent A B) :
    B.card + (P \ B.biUnion (neighborsIn A P)).card ≤ 4 := by
  let R := P \ B.biUnion (neighborsIn A P)
  have dis : Disjoint B R := (sep.mono_left sub).mono_right sdiff_subset
  have avoid {x y} (u : x ∈ B) (v : y ∈ R) (e : A.Adj x y) : False :=
    (mem_sdiff.mp v).2 (mem_biUnion.mpr ⟨x,u,mem_neighbors.mpr ⟨(mem_sdiff.mp v).1,e⟩⟩)
  change B.card + R.card ≤ 4
  rw [← card_union_of_disjoint dis]
  apply h.cap _ (union_subset_union sub (show R ⊆ P from sdiff_subset))
  intro x y i j e
  rcases mem_union.mp i with a|a <;> rcases mem_union.mp j with b|b
  · exact ind a b e
  · exact avoid a b e
  · exact avoid b a e.symm
  exact free (mem_sdiff.mp a).1 (mem_sdiff.mp b).1 e

private theorem shared_contact (h : Thin A (D ∪ P) 4) (sep : Disjoint D P)
    (free : Independent A P) (full : P.card = 4) (five : D.card = 5)
    {B : Finset Point} (sub : B ⊆ D) (left : Independent A B)
    (right : Independent A (D \ B)) :
    ∃ x ∈ B, ∃ y ∈ D \ B, ¬ A.Adj x y := by
  let H := fun S : Finset Point => S.biUnion (neighborsIn A P)
  have inc (S) : H S ⊆ P := by
    intro z m
    obtain ⟨_,_,a⟩ := mem_biUnion.mp m
    exact (mem_neighbors.mp a).1
  have cost (S) (i : S ⊆ D) (j : Independent A S) : S.card ≤ (H S).card := by
    have u := cut_contacts h sep free i j
    change S.card + (P \ H S).card ≤ 4 at u
    rw [card_sdiff_of_subset (inc S)] at u
    omega
  have dis : ¬ Disjoint (H B) (H (D \ B)) := by
    intro apart
    have r := card_le_card (union_subset (inc B) (inc (D \ B)))
    rw [card_union_of_disjoint apart] at r
    have := cost B sub left
    have := cost (D \ B) sdiff_subset right
    have := card_sdiff_add_card_eq_card sub
    omega
  obtain ⟨z,u,v⟩ := not_disjoint_iff.mp dis
  obtain ⟨x,i,a⟩ := mem_biUnion.mp u
  obtain ⟨y,j,b⟩ := mem_biUnion.mp v
  exact ⟨x,i,y,j,fun e => h.tf (mem_union_left _ (sub i))
    (mem_union_left _ (mem_sdiff.mp j).1) (mem_union_right _ (mem_neighbors.mp a).1)
    e (mem_neighbors.mp a).2 (mem_neighbors.mp b).2⟩

theorem five_blank_edges (h : Rows A L) (five : (blank L).card = 5)
    (many : 19 ≤ (once L).card) : mass A (blank L) ≤ 10 := by
  obtain ⟨a,full⟩ : ∃ a, (group L a).card = 4 := by
    by_contra! no
    have sum := sum_le_sum (s := univ) fun i _ =>
      show (group L i).card ≤ 3 by have := h.private_cap i; have := no i; omega
    rw [← Frozen.private_total,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at sum
    omega
  let D := blank L
  change D.card = 5 at five
  by_cases low : ∀ x ∈ D, (neighborsIn A D x).card ≤ 2
  · have := sum_le_sum low
    rw [sum_const,smul_eq_mul,five] at this
    exact this
  push Not at low
  obtain ⟨v,m,big⟩ := low
  let B := neighborsIn A D v
  have sub : B ⊆ D := filter_subset _ _
  have size : B.card = 3 := by
    have cap : B.card ≤ 3 := h.blanks.deg m
    change 2 < B.card at big
    omega
  have two : (D \ B).card = 2 := by rw [card_sdiff_of_subset sub,five,size]
  have left : Independent A B := neighbors_independent h.blanks.tf m
  have right : Independent A (D \ B) := by
    intro x y i j e
    have vx : v ≠ x := by
      intro eq
      rw [← eq] at e
      exact (mem_sdiff.mp j).2 (mem_neighbors.mpr ⟨(mem_sdiff.mp j).1,e⟩)
    have vy : v ≠ y := by
      intro eq
      rw [← eq] at e
      exact (mem_sdiff.mp i).2 (mem_neighbors.mpr ⟨(mem_sdiff.mp i).1,e.symm⟩)
    have more : ({v,x,y} : Finset Point) ⊆ D \ B := by
      have u : v ∈ D \ B := mem_sdiff.mpr ⟨m,fun k => (mem_neighbors.mp k).2.ne rfl⟩
      exact insert_subset u (insert_subset i (singleton_subset_iff.mpr j))
    have := card_le_card more
    rw [card_insert_of_notMem (show v ∉ ({x,y} : Finset Point) by simp [vx,vy]),card_pair_eq_two_iff.mpr e.ne] at this
    omega
  obtain ⟨small,ind⟩ := h.private_part a
  obtain ⟨x,i,y,j,no⟩ := shared_contact small (blank_disjoint L a) ind full five sub left right
  have cap (z) (_ : z ∈ B) : (neighborsIn A (D \ B) z).card ≤ 2 :=
    (card_le_card (filter_subset _ _)).trans two.le
  have strict : (neighborsIn A (D \ B) x).card < 2 := by
    by_contra! high
    have eq : neighborsIn A (D \ B) x = D \ B :=
      eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    exact no (mem_neighbors.mp (eq.symm.subset j)).2
  have cost := sum_lt_sum cap ⟨x,i,strict⟩
  rw [sum_const,smul_eq_mul,size] at cost
  change links A B (D \ B) < 3 * 2 at cost
  have split := links_join (G := A) (show Disjoint (D \ B) B from sdiff_disjoint)
  rw [sdiff_union_of_subset sub,← links_self A B,← links_self A (D \ B),
    links_independent left,links_independent right,links_flip A (D \ B)] at split
  change mass A D ≤ 10
  omega

end Erdos151.MarkSums
