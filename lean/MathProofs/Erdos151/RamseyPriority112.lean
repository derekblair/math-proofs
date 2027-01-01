import MathProofs.Erdos151.RamseyTie111

/-! At adjusted minimum 94, give priority to a seven, then a six.
If there is no minimizing seven at least four sixes minimize. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Quiet111
open Window94

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}

def ties (G : SimpleGraph V) (S : Finset V) (k : ℕ) :=
  S.filter fun v => (neighborsIn G S v).card = k ∧ 94 + 10*k = score G S v

/-- Charge one unit for a six attaining 94, two for a seven.
For a vertex missing equality the even score pays at least two. -/
theorem priority (h : Thin G S 7) (n : S.card = 26) (m : mass G S = 154)
    (lo : ∀ v ∈ S, 94 + 10*(neighborsIn G S v).card ≤ score G S v) :
    4 ≤ (ties G S 6).card + 2*(ties G S 7).card := by
  let d := fun v => (neighborsIn G S v).card
  have total : ∑ v ∈ S, score G S v = 4004 := by
    have eq := sum_congr (s₁ := S) rfl (fun _ i => h.mass_split i)
    rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,n,m,rowsum_total] at eq
    unfold score
    rw [sum_add_distrib,← mul_sum]
    exact eq
  have line (v) (i : v ∈ S) :
      89 + 11*d v ≤ score G S v +
        (if d v = 6 ∧ 94 + 10*6 = score G S v then 1 else 0) +
        2*(if d v = 7 ∧ 94 + 10*7 = score G S v then 1 else 0) := by
    have bound : d v ≤ 7 := h.deg i
    have low : 94 + 10*d v ≤ score G S v := lo v i
    obtain ⟨c,e⟩ := mass_even G (dual G S v)
    have even : score G S v = 2*(c + d v*d v) := by rw [score,e,mul_add]
    split_ifs <;> omega
  have t := sum_le_sum line
  have deg : ∑ v ∈ S, d v = 154 := m
  rw [sum_add_distrib,sum_const,smul_eq_mul,n,← mul_sum,deg,
    sum_add_distrib,sum_add_distrib,total,← card_filter,← mul_sum,← card_filter] at t
  unfold ties
  unfold d at t
  omega

theorem high_minimum (h : Thin G S 7) (n : S.card = 26) (m : mass G S = 154)
    (lo : ∀ v ∈ S, 94 + 10*(neighborsIn G S v).card ≤ score G S v) :
    Minimum G S 10 [(7,33)] ∨
      (4 ≤ (ties G S 6).card ∧ Minimum G S 10 [(6,41)]) := by
  have pick (k c : ℕ) (eq : 94 + 10*k = 2*c + 2*(k*k)) (pos : 0 < (ties G S k).card) :
      Minimum G S 10 [(k,c)] := by
    obtain ⟨x,i⟩ := card_pos.mp pos
    obtain ⟨j,d,f⟩ := mem_filter.mp i
    refine ⟨x,j,c,by simp [d],?_,?_⟩
    · rw [score,d] at f
      omega
    intro y l
    rw [d,← f]
    have := lo y l
    omega
  by_cases yes : 0 < (ties G S 7).card
  · exact .inl (pick 7 33 rfl yes)
  have := priority h n m lo
  exact .inr ⟨by omega,pick 6 41 rfl (by omega)⟩

end Erdos151.Quiet111
