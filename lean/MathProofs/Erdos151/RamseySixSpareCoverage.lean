import MathProofs.Erdos151.RamseySixSpareFrame

/-! Coverage at the two degree-six vertices forces an internal neighbor
at every closed blank. When no edge joins the closed and free blanks,
at least three contacts from free blanks to triples are necessary. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks.Spare42
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point}

def Covered (A : SimpleGraph Point) (L : Point → Label) : Prop :=
  ∀ u ∈ blank L, ∀ v, u ≠ v → ¬ A.Adj u v → ∃ w, A.Adj u w ∧ A.Adj v w

set_option synthInstance.maxSize 2048 in
theorem covered {X : Point → Finset Point}
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X) :
    Covered g.graph L := by
  intro u i v ne no
  rcases (conditions ok).2.2.1 u v ne no with left|right
  · exact not_disjoint_iff.mp left
  have zero : (L u).card = 0 := (mem_filter.mp i).2
  rw [card_eq_zero.mp zero] at right
  exact (right (by simp)).elim

theorem Frame.internal (f : Frame A L y z) (c : Covered A L) (i : x ∈ closedSet A L) :
    1 ≤ (neighborsIn A (closedSet A L) x).card := by
  obtain ⟨u,h⟩ := card_pos.mp (show 0 < (neighborsIn A (triples L) y ∩
    neighborsIn A (triples L) z).card by rw [f.common]; decide)
  obtain ⟨a,b⟩ := mem_inter.mp h
  have m := (mem_sdiff.mp i).1
  have no {v} (j : v ∈ triples L) (e : A.Adj x v) : False :=
    (mem_sdiff.mp i).2 (positive_free f.data.base m (by rw [mem_triple.mp j]; decide) e)
  have hit {w} (row : ∀ v, A.Adj w v → v ∈ triples L ∪ closedSet A L)
      (edge : A.Adj w u) (miss : ¬ A.Adj x w) : 1 ≤ (neighborsIn A (closedSet A L) x).card := by
    have ne : x ≠ w := fun eq => no (mem_neighbors.mp a).1 (by rwa [eq])
    obtain ⟨v,e,d⟩ := c x m w ne miss
    have j := (mem_union.mp (row v d)).resolve_left (fun j => no j e)
    exact card_pos.mpr ⟨v,mem_neighbors.mpr ⟨j,e⟩⟩
  by_cases xy : A.Adj x y
  · apply hit f.right (mem_neighbors.mp b).2
    exact fun xz => disjoint_left.mp f.apart (mem_neighbors.mpr ⟨i,xy.symm⟩)
      (mem_neighbors.mpr ⟨i,xz.symm⟩)
  exact hit f.left (mem_neighbors.mp a).2 xy

theorem Frame.contacts (f : Frame A L y z) (c : Covered A L)
    (none : links A (freeBlanks A L) (closedSet A L) = 0) :
    3 ≤ links A (blank L) (triples L) := by
  obtain ⟨u,v,ne,eq⟩ := card_eq_two.mp f.free
  have iu : u ∈ freeBlanks A L := by rw [eq]; simp
  have iv : v ∈ freeBlanks A L := by rw [eq]; simp
  have e := free_edge f.data.base iu iv ne
  have hit (x) (i : x ∈ freeBlanks A L) (w)
      (row : ∀ t, A.Adj w t → t ∈ triples L ∪ closedSet A L) :
      ∃ t ∈ neighborsIn A (triples L) x, A.Adj w t := by
    obtain ⟨diff,no⟩ := f.nonfree row i
    obtain ⟨t,a,b⟩ := c x (mem_filter.mp i).1 w diff no
    have out : t ∉ closedSet A L := by
      intro j
      have low := card_pos.mpr (show (neighborsIn A (closedSet A L) x).Nonempty from
        ⟨t,mem_neighbors.mpr ⟨j,a⟩⟩)
      have high := single_le_sum (f := fun q => (neighborsIn A (closedSet A L) q).card)
        (fun _ _ => Nat.zero_le _) i
      unfold links at none
      omega
    exact ⟨t,mem_neighbors.mpr ⟨(mem_union.mp (row t b)).resolve_right out,a⟩,b⟩
  obtain ⟨a,i,ya⟩ := hit u iu y f.left
  obtain ⟨b,j,yb⟩ := hit v iv y f.left
  have ab : a ≠ b := by
    rintro rfl
    exact f.data.base.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) e
      (mem_neighbors.mp i).2 (mem_neighbors.mp j).2
  have bound := links_mono (G := A) (U := triples L)
    (show freeBlanks A L ⊆ blank L from filter_subset _ _)
  rw [eq,links,sum_pair ne] at bound
  by_contra! low
  have := card_pos.mpr (show (neighborsIn A (triples L) u).Nonempty from ⟨a,i⟩)
  have := card_pos.mpr (show (neighborsIn A (triples L) v).Nonempty from ⟨b,j⟩)
  have both (w) (m : w ∈ freeBlanks A L) (t) (n : t ∈ neighborsIn A (triples L) w)
      (yt : A.Adj y t) (one : (neighborsIn A (triples L) w).card ≤ 1) :
      t ∈ neighborsIn A (triples L) y ∩ neighborsIn A (triples L) z := by
    obtain ⟨q,r,zq⟩ := hit w m z f.right
    have same := card_le_one_iff.mp one n r
    exact mem_inter.mpr ⟨mem_neighbors.mpr ⟨(mem_neighbors.mp n).1,yt⟩,
      mem_neighbors.mpr ⟨(mem_neighbors.mp n).1,by rwa [same]⟩⟩
  exact ab (card_le_one_iff.mp f.common.le (both u iu a i ya (by omega)) (both v iv b j yb (by omega)))

end Erdos151.MarkSums.SixBlanks.Spare42
