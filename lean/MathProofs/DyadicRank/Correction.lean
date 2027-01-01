import MathProofs.DyadicRank.FourWalks

/-! The repeated-walk correction for simple undirected hosts. Degrees
count distinct neighbors. Both opposite-pair events may hold. -/
noncomputable section
namespace DyadicRank.Four
open Finset Matrix
variable {V : Type} [Fintype V] [DecidableEq V]

def degree (N : V → List V) (a : V) : ℚ := (N a).toFinset.card

theorem row_sum (N : V → List V) (a : V) :
    ∑ b, adjacency N a b = degree N a := by
  simp [adjacency, adj, degree, -List.mem_toFinset]

omit [Fintype V] in
theorem backtrack (N : V → List V) (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) (a b d : V) :
    walk (adjacency N) a b a d = adjacency N a b * adjacency N a d := by
  simp only [walk, adjacency, adj, of_apply, List.mem_toFinset, hs a b, hs a d]
  split_ifs <;> simp

def first (A : Mat V) :=
  ∑ a, ∑ b, ∑ c, ∑ d, if a = c then walk A a b c d else 0

def second (A : Mat V) :=
  ∑ a, ∑ b, ∑ c, ∑ d, if b = d then walk A a b c d else 0

def both (A : Mat V) :=
  ∑ a, ∑ b, ∑ c, ∑ d, if a = c then (if b = d then walk A a b c d else 0) else 0

theorem second_eq (A : Mat V) : second A = first A := by
  rw [first, second, sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro a _
  split
  · unfold walk
    ring
  · rfl

theorem first_eq (N : V → List V) (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) :
    first (adjacency N) = ∑ a, degree N a ^ 2 := by
  apply sum_congr rfl
  intro a _
  rw [pow_two, ← row_sum, sum_mul]
  apply sum_congr rfl
  intro b _
  rw [sum_comm, Finset.mul_sum]
  apply sum_congr rfl
  intro d _
  simp [backtrack N hs]

theorem both_eq (N : V → List V) (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) :
    both (adjacency N) = ∑ a, degree N a := by
  apply sum_congr rfl
  intro a _
  rw [← row_sum]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  simp [backtrack N hs]
  simp [adjacency, adj]

theorem corrected (N : V → List V) (hn : ∀ a, a ∉ N a)
    (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) :
    (trace ((adjacency N)^4) - 2*(∑ a, degree N a ^ 2) + (∑ a, degree N a))/8 =
      (Necklace.count 4 N : ℚ) := by
  have h : trace ((adjacency N)^4) - first (adjacency N) - second (adjacency N) +
      both (adjacency N) = ((Necklace.labeled 4 N).card : ℚ) := by
    rw [trace_eq, injective_sum N hn, first, second, both]
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro c _
    apply sum_congr rfl
    intro d _
    by_cases e : a = c <;> by_cases f : b = d <;> simp [e,f]
  rw [second_eq, first_eq N hs, both_eq N hs,
    Necklace.normalization (by decide : 3 ≤ 4) N hs] at h
  rw [Necklace.count_eq (by decide : 3 ≤ 4) N hs]
  push_cast at h
  linarith

end DyadicRank.Four
