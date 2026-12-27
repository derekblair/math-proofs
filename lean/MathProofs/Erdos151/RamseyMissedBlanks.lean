import MathProofs.Erdos151.RamseyTenReserve

/-! When two doubles consume the entire blank load, the blanks
they miss can only find low degrees at small labels. Five units
of gain cannot pay for two distinct such neighbors. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {D H : Finset Point}

private theorem missing_pay (i d : ℕ) (small : i ≤ 1) (low : 5 ≤ d) (high : d < 8) :
    3 ≤ gain i d := by
  interval_cases i <;> interval_cases d <;> decide

theorem missed_independent (h : Rows A L) (upper : mass A univ ≤ 256)
    (cheap : gains A L ≤ 5) (silent : ∀ x ∈ D, ∀ y, A.Adj x y → (L y).card ≤ 1) :
    Independent A D := by
  have paid (x) (m : x ∈ D) :
      ∃ y, A.Adj x y ∧ 3 ≤ gain (L y).card (neighborsIn A univ y).card := by
    have hit := deficient_neighbor h.thin upper x
    rw [← card_filter] at hit
    obtain ⟨y,i⟩ := card_pos.mp hit
    obtain ⟨j,low⟩ := mem_filter.mp i
    have e := (mem_neighbors.mp j).2
    exact ⟨y,e,missing_pay _ _ (silent x m y e) (min_five h.thin y) low⟩
  intro x y i j e
  obtain ⟨a,u,p⟩ := paid x i
  obtain ⟨b,v,q⟩ := paid y j
  have ne : a ≠ b := by
    rintro rfl
    exact h.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) e u v
  have bound := sum_le_sum_of_subset (f := fun z =>
    gain (L z).card (neighborsIn A univ z).card) (subset_univ ({a,b} : Finset Point))
  rw [sum_pair ne] at bound
  unfold gains at cheap
  omega

/-- In a triangle-free five-set with five edges, the complement
of an independent triple is independent too. -/
theorem remaining_pair (tf : TriangleFreeOn A univ) (sub : H ⊆ D)
    (two : H.card = 2) (five : D.card = 5) (edges : mass A D = 10)
    (free : Independent A (D \ H)) : Independent A H := by
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp two
  by_cases e : A.Adj x y
  · let B := D \ {x,y}
    have size : B.card = 3 := by
      rw [show B = D \ {x,y} from rfl,card_sdiff_of_subset sub,
        card_pair_eq_two_iff.mpr ne,five]
    have dis : Disjoint (neighborsIn A B x) (neighborsIn A B y) :=
      disjoint_left.mpr fun z i j => tf (mem_univ _) (mem_univ _) (mem_univ _)
        e (mem_neighbors.mp i).2 (mem_neighbors.mp j).2
    have cut := card_le_card (show neighborsIn A B x ∪ neighborsIn A B y ⊆ B from
      union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint dis,size] at cut
    have cap := LowPairs.mass_bound tf {x,y}
    rw [card_pair_eq_two_iff.mpr ne] at cap
    have split := links_join (G := A) (show Disjoint (D \ {x,y}) {x,y} from sdiff_disjoint)
    rw [sdiff_union_of_subset sub,edges,← links_self A (D \ {x,y}),links_independent free,
      links_flip,links,sum_pair ne] at split
    unfold B at cut
    omega
  exact (ActiveCuts.one_independent A y).insert_of fun _ i => by rw [mem_singleton.mp i]; exact e

theorem two_contacts (h : Rows A L) (upper : mass A univ ≤ 256)
    (t : (blank L).card = 5) (edges : mass A (blank L) = 10)
    (cheap : blankLoad A L + gains A L ≤ 5) {x y : Point} (ne : x ≠ y)
    (two : (L x).card = 2) (same : L x = L y)
    (spent : (neighborsIn A (blank L) x).card + (neighborsIn A (blank L) y).card = 2)
    (load : blankLoad A L = 2) :
    let H := neighborsIn A (blank L) x ∪ neighborsIn A (blank L) y
    H.card = 2 ∧ Independent A H := by
  let H := neighborsIn A (blank L) x ∪ neighborsIn A (blank L) y
  have sub : H ⊆ blank L := union_subset (filter_subset _ _) (filter_subset _ _)
  have silent (v) (m : v ∈ blank L \ H) (z) (e : A.Adj v z) : (L z).card ≤ 1 := by
    have a : v ∈ neighborsIn A (blank L) z := mem_neighbors.mpr ⟨(mem_sdiff.mp m).1,e.symm⟩
    have out : z ∉ ({x,y} : Finset Point) := by
      intro i
      apply (mem_sdiff.mp m).2
      rcases mem_insert.mp i with rfl|j
      · exact mem_union_left _ a
      rw [mem_singleton.mp j] at a
      exact mem_union_right _ a
    have bound := sum_le_sum_of_subset
      (f := fun u => (neighborsIn A (blank L) u).card * extra (L u).card)
      (subset_univ (insert z {x,y}))
    rw [sum_insert out,sum_pair ne,← same,two,show extra 2 = 1 by rfl,mul_one,mul_one] at bound
    by_contra! many
    have pos := Nat.mul_pos (card_pos.mpr (show (neighborsIn A (blank L) z).Nonempty from ⟨v,a⟩))
      (show 0 < extra (L z).card by unfold extra; omega)
    unfold blankLoad at load
    omega
  have free := missed_independent h upper (by omega) silent
  have size := h.blanks.cap _ sdiff_subset free
  rw [card_sdiff_of_subset sub,t] at size
  have eq : H.card = 2 := by
    have bound : H.card ≤ (neighborsIn A (blank L) x).card +
        (neighborsIn A (blank L) y).card := card_union_le _ _
    omega
  exact ⟨eq,remaining_pair h.thin.tf sub eq t edges free⟩

end Erdos151.MarkSums
