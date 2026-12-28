import MathProofs.Erdos151.RamseySevenRoomDense

/-! At six blank edges every blank uses all seven places.
A double on the full mark and a group of size at least three
can meet only a blank of degree two missing that second group. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SevenRoom
open Frozen EightBlanks

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6} {x y : Point} {z : Point}

structure Tight (A : SimpleGraph Point) (L : Point → Label) (a : Fin 6) : Prop
    extends Cost A L a 4 6 where
  mass_eq : mass A (blank L) = 12
  ten : links A (blank L) (group L a) = 10
  used : ∀ x ∈ blank L,
    (neighborsIn A (blank L) x).card + (neighborsIn A (once L) x).card = 7
  paid : ∃ i ∈ univ.erase a, (group L i).card = 2 ∧ 0 < extra A L 4 6 i

theorem Room.tight (u : Room A L a) : Tight A L a := by
  have c := u.sparse u.few
  have bal := c.balance
  have cap := u.total
  rw [group_sum] at cap
  have := c.low
  have := u.full_cost
  obtain ⟨_,even⟩ := mass_even A (blank L)
  have eq : mass A (blank L) = 12 := by omega
  obtain ⟨w,m,one⟩ : ∃ w ∈ blank L, (neighborsIn A (blank L) w).card = 1 := by
    by_contra! no
    have each (w) (m : w ∈ blank L) : 2 ≤ (neighborsIn A (blank L) w).card := by
      have := u.degree m
      have := no w m
      omega
    have t := sum_le_sum each
    rw [sum_const,smul_eq_mul,u.seven] at t
    change 7*2 ≤ mass A (blank L) at t
    omega
  obtain ⟨i,j,few⟩ := u.small
  obtain ⟨two,more⟩ := u.pair_cost m one few
  have pos : 0 < extra A L 4 6 i := by unfold extra; omega
  rw [← add_sum_erase _ _ j] at bal
  refine ⟨c,eq,by omega,?_,i,j,two,pos⟩
  intro x k
  by_contra ne
  have t := sum_lt_sum u.places ⟨x,k,lt_of_le_of_ne (u.places x k) ne⟩
  rw [sum_add_distrib,sum_const,smul_eq_mul,u.seven] at t
  change mass A (blank L) + links A (blank L) (once L) < 7 * 7 at t
  omega

theorem Tight.six (u : Tight A L a) (three : (group L b).card = 3) :
    links A (blank L) (group L b) = 6 := by
  obtain ⟨i,j,two,pos⟩ := u.paid
  have ne : b ≠ a := by rintro rfl; have := u.full; omega
  have zero : ¬ 0 < extra A L 4 6 b := by
    intro q
    have eq := u.toCost.unique j pos (mem_erase.mpr ⟨ne,mem_univ _⟩) q
    rw [eq] at two
    omega
  have := u.line b
  unfold extra at zero
  omega

theorem Tight.outside (u : Tight A L a) (cover : CoversBlanks A L)
    (two : (L z).card = 2) (m : x ∈ blank L) (e : A.Adj z x)
    {i} (out : i ∉ L z) : 1 ≤ (neighborsIn A (group L i) x).card := by
  have j : z ∈ offRow L i := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,two⟩,out⟩
  have hit := card_pos.mpr (cover i x m)
  have pay := card_pos.mpr (show (neighborsIn A (offRow L i) x).Nonempty from
    ⟨z,mem_neighbors.mpr ⟨j,e.symm⟩⟩)
  have space := u.rows.row_budget_on i {x}
  rw [links_flip A (offRow L i)] at space
  simp only [links,sum_singleton,card_singleton] at space
  have eq := private_sum A L x
  rw [← add_sum_erase _ _ (mem_univ i)] at eq
  have := u.used x m
  omega

theorem Tight.hit (u : Tight A L a) (cover : CoversBlanks A L)
    (ne : a ≠ b) (lab : L z = {a,b}) (big : 3 ≤ (group L b).card)
    (m : x ∈ blank L) (e : A.Adj z x) :
    (neighborsIn A (blank L) x).card = 2 ∧ 1 ≤ (neighborsIn A (group L a) x).card ∧
      x ∈ missed A L b ∧ (group L b).card = 3 := by
  have j : b ∈ univ.erase a := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have two : (L z).card = 2 := by rw [lab,card_pair_eq_two_iff.mpr ne]
  have each (i) (k : i ∈ (univ.erase a).erase b) :
      1 ≤ (neighborsIn A (group L i) x).card := by
    apply u.outside cover two m e
    rw [lab,mem_insert,mem_singleton,not_or]
    exact ⟨(mem_erase.mp (mem_erase.mp k).2).1,(mem_erase.mp k).1⟩
  have t := sum_le_sum each
  rw [sum_const,smul_eq_mul,card_erase_of_mem j,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin] at t
  have eq := private_sum A L x
  rw [← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ _ j] at eq
  have used := u.used x m
  have := u.toCost.toRoom.degree m
  have full := u.full
  by_cases one : (neighborsIn A (blank L) x).card = 1
  · have := u.toCost.toRoom.leaf m one a
    have := u.toCost.toRoom.leaf m one b
    omega
  have bound (i : Fin 6) (zero : (neighborsIn A (group L i) x).card = 0) :
      (group L i).card ≤ 3 := by
    have sub : ({x} : Finset Point) ⊆ missed A L i :=
      singleton_subset_iff.mpr (mem_filter.mpr ⟨m,zero⟩)
    have := missed_bound u.rows sub (by
      intro v w h k edge
      exact edge.ne ((mem_singleton.mp h).trans (mem_singleton.mp k).symm))
    rw [card_singleton] at this
    omega
  have pos : 1 ≤ (neighborsIn A (group L a) x).card := by
    by_contra! low
    have := bound a (by omega)
    omega
  have zero : (neighborsIn A (group L b) x).card = 0 := by omega
  have := bound b zero
  exact ⟨by omega,pos,mem_filter.mpr ⟨m,zero⟩,by omega⟩

end Erdos151.MarkSums.SevenRoom
