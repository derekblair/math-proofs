import MathProofs.Erdos151.RamseyMinimum

/-! Two tight cap-five cores descend to the same eleven-vertex graph.
At each earlier step the distant set gives the reverse inequality to
the edge floor in the cut. No catalogue assumption enters this descent. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}

/-- Order, edge count and the two data for the next cut. -/
def ChainStep (k n e q c : ℕ) : Prop :=
  (k = 2 ∧ n = 5 ∧ e = 5 ∧ q = 2 ∧ c = 1) ∨
  (k = 3 ∧ n = 8 ∧ e = 10 ∧ q = 5 ∧ c = 5) ∨
  (k = 4 ∧ n = 11 ∧ e = 15 ∧ q = 8 ∧ c = 10) ∨
  (k = 5 ∧ n = 14 ∧ e = 20 ∧ q = 11 ∧ c = 15)

theorem ChainStep.data {k n e q c : ℕ} (step : ChainStep k n e q c) :
    2 ≤ k ∧ k ≤ 5 ∧ n = q + 3 ∧ 2*e < n*3 ∧
    edgeFloor (k-1) q = c ∧ e + cutoff (k-2) ≤ n+c ∧
    ∀ d ≤ 1, n-(d+1) < cutoff (k-1) → e < edgeFloor (k-1) (n-(d+1)) + d := by
  rcases step with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ <;> decide +kernel

theorem Thin.chain_cut {k n e q c : ℕ} (h : Thin G S k) (size : S.card = n)
    (edges : mass G S = 2*e) (step : ChainStep k n e q c) :
    ∃ v ∈ S, (neighborsIn G S v).card = 2 ∧ (dual G S v).card = q ∧
      mass G (dual G S v) = 2*c := by
  obtain ⟨lo,hi,order,avg,floor,reverseBound,small⟩ := step.data
  have low : ∃ v ∈ S, (neighborsIn G S v).card ≤ 2 := by
    by_contra! no
    have t := sum_le_sum (s := S) fun x i =>
      show 3 ≤ (neighborsIn G S x).card from no x i
    rw [sum_const,smul_eq_mul,size,← mass,edges] at t
    omega
  obtain ⟨v,m,d⟩ := low
  have sub : Thin G (dual G S v) (k-1) := by
    have h' : Thin G S ((k-1)+1) := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact h'.away m
  obtain ⟨limit,lb⟩ := edge_bounds (k-1) (by omega) sub
  have count := dual_size (G := G) m
  have balance := h.mass_split m
  have two : (neighborsIn G S v).card = 2 := by
    by_contra ne
    have t := small _ (show (neighborsIn G S v).card ≤ 1 by omega) (by omega)
    rw [show n - ((neighborsIn G S v).card + 1) = (dual G S v).card by omega] at t
    have := h.cross m
    omega
  have cut : (dual G S v).card = q := by omega
  rw [cut,floor] at lb
  have upper := (edge_bounds (k-2) (by omega)
    (h.distant_cap m two (by omega : k = k-2+2))).1
  have := h.distant_count m
  exact ⟨v,m,two,cut,by omega⟩

/-- The three-regular alternative at every low vertex would leave a
strict surplus in the deletion sum. -/
theorem Thin.cut15_at25 (h : Thin G S 5) (n : S.card = 15) (m : mass G S = 50) :
    ∃ v ∈ S, (neighborsIn G S v).card = 3 ∧ (dual G S v).card = 11 ∧
      mass G (dual G S v) = 30 := by
  by_contra absent
  have line : S.card * 47 ≤ (S.card - 1) * mass G S := by
    apply h.line_bound
    intro v i
    obtain ⟨lo,hi⟩ := h.range15 n m i
    have := dual_size (G := G) i
    have base := (edge_bounds 4 (by decide) (h.away i)).2
    rcases show (neighborsIn G S v).card = 3 ∨ (neighborsIn G S v).card = 4 by omega with d | d
    · have q : (dual G S v).card = 11 := by omega
      have ne : mass G (dual G S v) ≠ 30 := fun eq => absent ⟨v,i,d,q,eq⟩
      obtain ⟨_,even⟩ := mass_even G (dual G S v)
      rw [q] at base
      change 30 ≤ _ at base
      rw [d]
      omega
    rw [show (dual G S v).card = 10 by omega] at base
    change 20 ≤ _ at base
    rw [d]
    omega
  rw [n,m] at line
  omega

end Erdos151
