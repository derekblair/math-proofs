import MathProofs.Erdos151.RamseySevenRoom

/-! After reserving the full group, at most one of the remaining
five groups can cost more than its linear lower bound. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SevenRoom
open Frozen EightBlanks

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6} {x y : Point}

def extra (A : SimpleGraph Point) (L : Point → Label) (r v : ℕ) (i : Fin 6) :=
  links A (blank L) (group L i) + v - r * (group L i).card

structure Cost (A : SimpleGraph Point) (L : Point → Label) (a : Fin 6) (r v : ℕ) : Prop
    extends Room A L a where
  line : ∀ i, r * (group L i).card ≤ links A (blank L) (group L i) + v
  low : 38 + 5*v ≤ mass A (blank L) + 14*r

variable {r v : ℕ}

theorem Room.full_cost (u : Room A L a) : 10 ≤ links A (blank L) (group L a) := by
  have := u.rows.full_contacts u.full
  have := u.seven
  omega

theorem Cost.balance (c : Cost A L a r v) :
    links A (blank L) (once L) + 5*v = links A (blank L) (group L a) + 14*r +
      ∑ i ∈ univ.erase a, extra A L r v i := by
  have each (i) (_ : i ∈ univ.erase a) :
      links A (blank L) (group L i) + v = r * (group L i).card + extra A L r v i := by
    have := c.line i
    unfold extra
    omega
  have t := sum_congr rfl each
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_fin,sum_add_distrib,← mul_sum] at t
  have p := c.eighteen
  rw [Frozen.private_total,← add_sum_erase _ _ (mem_univ a),c.full] at p
  rw [show (∑ i ∈ univ.erase a, (group L i).card) = 14 by omega] at t
  rw [← group_sum,← add_sum_erase _ _ (mem_univ a)]
  omega

theorem Cost.budget (c : Cost A L a r v) :
    (∑ i ∈ univ.erase a, extra A L r v i) ≤ 1 := by
  have t := c.toRoom.total
  rw [group_sum] at t
  have := c.toRoom.full_cost
  have := c.balance
  have := c.low
  omega

theorem Cost.single (c : Cost A L a r v) (i : b ∈ univ.erase a) :
    extra A L r v b ≤ 1 := by
  have t := c.budget
  rw [← add_sum_erase _ _ i] at t
  omega

theorem Cost.unique (c : Cost A L a r v) (i : b ∈ univ.erase a)
    (p : 0 < extra A L r v b) {j} (m : j ∈ univ.erase a) (q : 0 < extra A L r v j) :
    b = j := by
  by_contra ne
  have t := c.budget
  rw [← add_sum_erase _ _ i,← add_sum_erase _ _ (mem_erase.mpr ⟨ne.symm,m⟩)] at t
  omega

theorem Room.sparse (u : Room A L a) (few : mass A (blank L) < 16) : Cost A L a 4 6 := by
  have low := (edge_bounds 3 (by decide) u.rows.blanks).2
  rw [u.seven] at low
  change 12 ≤ mass A (blank L) at low
  exact ⟨u,seven_sparse_line u.rows u.seven few,by omega⟩

theorem Room.dense (u : Room A L a) (many : 16 ≤ mass A (blank L)) : Cost A L a 3 4 := by
  refine ⟨u,?_,by omega⟩
  intro i
  have := u.rows.private_cap i
  have := u.seven
  by_cases four : (group L i).card = 4
  · have := u.rows.full_contacts four
    omega
  by_cases three : (group L i).card = 3
  · have := u.rows.miss_three three
    omega
  by_cases two : (group L i).card = 2
  · have := u.rows.miss_two two
    omega
  omega

end Erdos151.MarkSums.SevenRoom
