import MathProofs.Erdos151.RamseySevenRoomCost

/-! If the blanks span at least eight edges, three blanks must
meet the full group twice. All three are leaves or all three miss
one group of three. Neither set contains an independent pair. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SevenRoom
open Frozen EightBlanks

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6} {x y : Point}

theorem Room.twice_bound (u : Room A L a) (m : x ∈ blank L) :
    (neighborsIn A (group L a) x).card ≤ 2 := by
  by_cases one : (neighborsIn A (blank L) x).card = 1
  · have := u.leaf m one a
    have := u.full
    omega
  have := u.degree m
  have := group_degree u.rows m a
  omega

theorem Cost.reason (c : Cost A L a 3 4) (m : x ∈ blank L)
    (hit : 2 ≤ (neighborsIn A (group L a) x).card) :
    ∃ i ∈ univ.erase a, 0 < extra A L 3 4 i ∧
      (((group L i).card = 2 ∧ (neighborsIn A (blank L) x).card = 1) ∨
       ((group L i).card = 3 ∧ x ∈ missed A L i)) := by
  by_cases one : (neighborsIn A (blank L) x).card = 1
  · obtain ⟨i,j,few⟩ := c.toRoom.small
    obtain ⟨two,high⟩ := c.toRoom.pair_cost m one few
    exact ⟨i,j,by unfold extra; omega,.inl ⟨two,one⟩⟩
  have deg := group_degree c.rows m a
  have := c.toRoom.degree m
  obtain ⟨i,j,big⟩ : ∃ i ∈ univ.erase a,
      (neighborsIn A (group L i) x).card + 2 < (group L i).card := by
    by_contra! small
    have t := sum_le_sum small
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin] at t
    have p := c.eighteen
    rw [Frozen.private_total,← add_sum_erase _ _ (mem_univ a),c.full] at p
    have eq := private_sum A L x
    rw [← add_sum_erase _ _ (mem_univ a)] at eq
    have := c.places x m
    omega
  have cap := c.single j
  unfold extra at cap
  have := c.seven
  have three : (group L i).card = 3 := by
    have := c.rows.private_cap i
    by_contra ne
    have := c.rows.full_contacts (show (group L i).card = 4 by omega)
    omega
  have := c.rows.missing_degree three m (by omega)
  exact ⟨i,j,by unfold extra; omega,.inr ⟨three,mem_filter.mpr ⟨m,by omega⟩⟩⟩

theorem Room.few (u : Room A L a) : mass A (blank L) < 16 := by
  by_contra! high
  have c := u.dense high
  let D := (blank L).filter fun z => 2 ≤ (neighborsIn A (group L a) z).card
  have each (z) (m : z ∈ blank L) :
      (neighborsIn A (group L a) z).card ≤ 1 +
        if 2 ≤ (neighborsIn A (group L a) z).card then 1 else 0 := by
    have := u.twice_bound m
    split <;> omega
  have count := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,u.seven,← card_filter] at count
  change links A (blank L) (group L a) ≤ 7 * 1 + D.card at count
  have := u.full_cost
  have sub : D ⊆ blank L := filter_subset _ _
  obtain ⟨I,s,two,ind⟩ := pair_of_three (u.rows.blanks.restrict sub).tf (by omega)
  obtain ⟨v,i,w,j,ne⟩ := one_lt_card.mp (show 1 < I.card by omega)
  obtain ⟨b,k,pos,why⟩ := c.reason (sub (s i)) (mem_filter.mp (s i)).2
  have all (z) (m : z ∈ I) :
      ((group L b).card = 2 ∧ (neighborsIn A (blank L) z).card = 1) ∨
      ((group L b).card = 3 ∧ z ∈ missed A L b) := by
    obtain ⟨d,l,q,t⟩ := c.reason (sub (s m)) (mem_filter.mp (s m)).2
    rwa [c.unique k pos l q]
  rcases why with ⟨g,one⟩|⟨g,_⟩
  · have second := ((all w j).resolve_right (fun h => by have := h.1; omega)).2
    have size := dual_size (G := A) (sub (s i))
    have := u.seven
    have := five_degree (u.rows.blanks.away (sub (s i))) (by omega)
      (mem_dual.mpr ⟨sub (s j),ne.symm,ind i j⟩)
    have inc : neighborsIn A (dual A (blank L) v) w ⊆ neighborsIn A (blank L) w :=
      filter_subset_filter _ sdiff_subset
    have := card_le_card inc
    omega
  have miss : I ⊆ missed A L b := fun z m =>
    ((all z m).resolve_left (fun h => by have := h.1; omega)).2
  have := missed_bound u.rows miss ind
  omega

end Erdos151.MarkSums.SevenRoom
