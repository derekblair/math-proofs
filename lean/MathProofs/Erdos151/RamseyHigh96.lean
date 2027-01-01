import MathProofs.Erdos151.RamseyNo17

/-! Split the twelve possible minimum branches after score 76.
The four remaining branches carry both a bound on the neighbor
degree sum at every vertex and an exact count with surplus. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Window96
open Window94

def through76 : List (ℕ × ℕ) :=
  [(4,44),(5,37),(5,38),(6,30),(6,31),(6,32),(7,25),(7,26)]

def above76 : List (ℕ × ℕ) := [(5,39),(5,40),(6,33),(6,34)]

theorem split76 : ∀ p ∈ Window95.outer12, p ∈ through76 ∨ p ∈ above76 := by decide

theorem upper_score : ∀ p ∈ above76, 10*p.1 + 78 ≤ 2*p.2 + 2*(p.1*p.1) := by decide

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}

def atScore (G : SimpleGraph V) (S : Finset V) (z : ℕ) (v : V) :=
  score G S v = 10*(neighborsIn G S v).card + z

def surplus (G : SimpleGraph V) (S : Finset V) (v : V) :=
  score G S v - (10*(neighborsIn G S v).card + 82)

structure High (G : SimpleGraph V) (S : Finset V) : Prop where
  choice : Minimum G S 10 above76
  quota : ∀ v ∈ S, rowsum G S v + 5*(neighborsIn G S v).card ≤
    29 + (neighborsIn G S v).card * (neighborsIn G S v).card
  balance : 10 + ∑ v ∈ S, surplus G S v =
    4*(S.filter (fun v => atScore G S 78 v)).card + 2*(S.filter (fun v => atScore G S 80 v)).card

/-- Retain the full contribution of every vertex scoring above 82. -/
theorem high_of_minimum (h : Thin G S 7) (n : S.card = 25) (m : mass G S = 136)
    (root : Minimum G S 10 above76) : High G S := by
  obtain ⟨v,i,c,k,e,best⟩ := root
  have first : 10*(neighborsIn G S v).card + 78 ≤ score G S v := by
    rw [score,e]
    exact upper_score _ k
  refine ⟨⟨v,i,c,k,e,best⟩,?_,?_⟩
  · intro w j
    have second := best w j
    have splitMass := h.mass_split j
    unfold score at first second
    omega
  have line (w) (j : w ∈ S) :
      score G S w + 4*(if atScore G S 78 w then 1 else 0) +
        2*(if atScore G S 80 w then 1 else 0) =
      10*(neighborsIn G S w).card + 82 + surplus G S w := by
    have second := best w j
    obtain ⟨_,even⟩ := mass_even G (dual G S w)
    unfold atScore surplus
    unfold score at first second ⊢
    split_ifs <;> omega
  have t := sum_congr (s₁ := S) rfl line
  unfold score at t
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,n] at t
  rw [← rowsum_total] at t
  have eq := sum_congr (s₁ := S) rfl fun _ j => h.mass_split j
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,n,m] at eq
  unfold mass at m
  omega

theorem alternative (h : Thin G S 7) (n : S.card = 25) (m : mass G S = 136) :
    Minimum G S 10 through76 ∨ High G S := by
  obtain ⟨v,i,c,k,e,best⟩ := Window95.at68_reduced h n m
  rcases split76 _ k with small|large
  · exact .inl ⟨v,i,c,small,e,best⟩
  exact .inr (high_of_minimum h n m ⟨v,i,c,large,e,best⟩)

omit [Fintype V] in
theorem High.counts (h : High G S) :
    3 ≤ (S.filter (fun v => atScore G S 78 v)).card + (S.filter (fun v => atScore G S 80 v)).card ∧
    ((S.filter (fun v => atScore G S 78 v)).card = 0 → 5 ≤ (S.filter (fun v => atScore G S 80 v)).card) := by
  have := h.balance
  omega

end Erdos151.Window96
