import MathProofs.Erdos151.RamseySevenLeaves

/-! With seven blanks and eighteen private vertices suppose each
blank has at most seven neighbors among these twenty-five vertices.
A leaf then has exactly two nonneighbors in every private group. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SevenRoom
open Frozen EightBlanks

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6} {x y : Point}

structure Room (A : SimpleGraph Point) (L : Point → Label) (a : Fin 6) : Prop where
  rows : Rows A L
  seven : (blank L).card = 7
  eighteen : (once L).card = 18
  full : (group L a).card = 4
  places : ∀ x ∈ blank L,
    (neighborsIn A (blank L) x).card + (neighborsIn A (once L) x).card ≤ 7

theorem Room.total (u : Room A L a) :
    mass A (blank L) + (∑ i, links A (blank L) (group L i)) ≤ 49 := by
  have t := sum_le_sum u.places
  rw [sum_add_distrib,sum_const,smul_eq_mul,u.seven] at t
  rw [group_sum]
  exact t

theorem Room.degree (u : Room A L a) (m : x ∈ blank L) :
    1 ≤ (neighborsIn A (blank L) x).card := by
  have low := (edge_bounds 2 (by decide) (u.rows.blanks.away m)).1
  change (dual A (blank L) x).card < 6 at low
  have := dual_size (G := A) m
  have := u.seven
  omega

theorem Room.small (u : Room A L a) : ∃ i ∈ univ.erase a, (group L i).card ≤ 2 := by
  by_contra! big
  have each (i) (m : i ∈ univ.erase a) : 3 ≤ (group L i).card := big i m
  have t := sum_le_sum each
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at t
  have p := u.eighteen
  rw [Frozen.private_total,← add_sum_erase _ _ (mem_univ a),u.full] at p
  omega

theorem Room.leaf (u : Room A L a) (m : x ∈ blank L)
    (one : (neighborsIn A (blank L) x).card = 1) (i : Fin 6) :
    (group L i).card = (neighborsIn A (group L i) x).card + 2 := by
  have size : (dual A (blank L) x).card = 5 := by
    have := dual_size (G := A) m
    have := u.seven
    omega
  have each (j : Fin 6) (_ : j ∈ univ) := five_outside u.rows j m size
  by_contra ne
  have t := sum_lt_sum each ⟨i,mem_univ _,lt_of_le_of_ne (each i (mem_univ _)) ne⟩
  rw [← Frozen.private_total,u.eighteen,sum_add_distrib,private_sum,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin] at t
  have := u.places x m
  omega

def missed (A : SimpleGraph Point) (L : Point → Label) (i : Fin 6) :=
  (blank L).filter fun z => (neighborsIn A (group L i) z).card = 0

theorem missed_bound (h : Rows A L) {I : Finset Point} (s : I ⊆ missed A L b)
    (ind : Independent A I) : I.card + (group L b).card ≤ 4 := by
  have sub : I ⊆ blank L := s.trans (filter_subset _ _)
  have avoid (v) (i : v ∈ I) (w) (j : w ∈ group L b) (e : A.Adj v w) : False := by
    have := (mem_filter.mp (s i)).2
    have := card_pos.mpr (show (neighborsIn A (group L b) v).Nonempty from
      ⟨w,mem_neighbors.mpr ⟨j,e⟩⟩)
    omega
  obtain ⟨small,free⟩ := h.private_part b
  rw [← card_union_of_disjoint ((blank_disjoint L b).mono_left sub)]
  exact small.cap _ (union_subset_union sub Subset.rfl) (ind.combine free avoid)

theorem Room.pair_cost (u : Room A L a) (m : x ∈ blank L)
    (one : (neighborsIn A (blank L) x).card = 1) (few : (group L b).card ≤ 2) :
    (group L b).card = 2 ∧ 3 ≤ links A (blank L) (group L b) := by
  have eq := u.leaf m one b
  have sub : missed A L b ⊆ blank L := filter_subset _ _
  have thin : Thin A (missed A L b) 2 := by
    refine ⟨(u.rows.blanks.restrict sub).tf,?_⟩
    intro I s ind
    have := missed_bound u.rows s ind
    omega
  have each (z) (_ : z ∈ blank L) :
      1 ≤ (if (neighborsIn A (group L b) z).card = 0 then 1 else 0) +
        (neighborsIn A (group L b) z).card := by split <;> omega
  have count := sum_le_sum each
  rw [sum_const,smul_eq_mul,mul_one,u.seven,sum_add_distrib,← card_filter] at count
  change 7 ≤ (missed A L b).card + links A (blank L) (group L b) at count
  have hi := (edge_bounds 2 (by decide) thin).1
  change (missed A L b).card < 6 at hi
  refine ⟨by omega,?_⟩
  by_contra! low
  have := five_degree thin (by omega) (x := x) (mem_filter.mpr ⟨m,by omega⟩)
  have inc : neighborsIn A (missed A L b) x ⊆ neighborsIn A (blank L) x :=
    filter_subset_filter _ sub
  have := card_le_card inc
  omega

end Erdos151.MarkSums.SevenRoom
