import Mathproofs.Combinatorics.TournamentMedianOrders

/-! Exact capacity arithmetic and actual tournament packing for a signed
star forest. All stars have one center and a positive number of leaves. -/

namespace Sumner.StarForest

open scoped BigOperators
open Sumner.MedianOrders (Tournament inPool outPool)

def capacity : List ℕ → ℕ
  | [] => 0
  | [y] => 2*y
  | y :: z :: ys => max (2*y) (y+1+capacity (z :: ys))

private theorem capacity_step (y : ℕ) (ys : List ℕ) (hy : 0 < y) :
    capacity (y :: ys) = max (2*y) (y+1+capacity ys) := by
  cases ys with
  | nil =>
    simp only [capacity, Nat.add_zero]
    rw [max_eq_left (by omega : y+1 ≤ 2*y)]
  | cons z zs => rfl

/-- The recursion is exactly the maximum-prefix requirement, not merely
    a convenient upper bound. The prefix spends actual star orders. -/
theorem capacity_iff_prefix (ys : List ℕ) (positive : ∀ y ∈ ys, 0 < y) (M : ℕ) :
    capacity ys ≤ M ↔
      ∀ pre y tail, ys = pre ++ y :: tail → pre.sum + pre.length + 2*y ≤ M := by
  induction ys generalizing M with
  | nil =>
    constructor
    · intro _ pre y tail he
      cases pre <;> simp at he
    · intro _
      simp [capacity]
  | cons y ys ih =>
    have hy := positive y (by simp)
    have hpos : ∀ z ∈ ys, 0 < z := fun z hz => positive z (by simp [hz])
    rw [capacity_step y ys hy, max_le_iff]
    constructor
    · rintro ⟨head,rest⟩ pre z tail he
      cases pre with
      | nil =>
        have hh : y = z := (List.cons.inj he).1
        subst z
        simpa using head
      | cons a pre =>
        obtain ⟨rfl,ht⟩ := List.cons.inj he
        have hc : capacity ys ≤ M - (y+1) := by omega
        have hr := (ih hpos (M - (y+1))).mp hc pre z tail ht
        simp only [List.sum_cons,List.length_cons]
        omega
    · intro hp
      have hFirst : 2*y ≤ M := by simpa using hp [] y ys rfl
      have hTail := (ih hpos (M - (y+1))).mpr (by
        intro pre z tail he
        have hh := hp (y :: pre) z tail (congrArg (List.cons y) he)
        simp only [List.sum_cons,List.length_cons] at hh
        omega)
      exact ⟨hFirst,by omega⟩

theorem total_plus_count_le_capacity (ys : List ℕ) (positive : ∀ y ∈ ys, 0 < y) :
    ys.sum + ys.length ≤ capacity ys := by
  induction ys with
  | nil => simp [capacity]
  | cons y ys ih =>
    have hy := positive y (by simp)
    have ht := ih (fun z hz => positive z (by simp [hz]))
    rw [capacity_step y ys hy]
    have hh := le_max_right (2*y) (y+1+capacity ys)
    simp only [List.sum_cons,List.length_cons]
    omega

theorem capacity_le_double_total (ys : List ℕ) (positive : ∀ y ∈ ys, 0 < y) :
    capacity ys ≤ 2*ys.sum := by
  induction ys with
  | nil => simp [capacity]
  | cons y ys ih =>
    have hy := positive y (by simp)
    have ht := ih (fun z hz => positive z (by simp [hz]))
    rw [capacity_step y ys hy, max_le_iff]
    simp only [List.sum_cons]
    omega

/-- Largest-bundle upper bound; only the sorted hypothesis is used to
    compare the next largest bundle with the current one. -/
theorem capacity_le_total_add_largest_add_count (y : ℕ) (ys : List ℕ)
    (positive : ∀ z ∈ y :: ys, 0 < z)
    (sorted : (y :: ys).Pairwise (fun a b => b ≤ a)) :
    capacity (y :: ys) + 1 ≤ (y :: ys).sum + y + (y :: ys).length := by
  induction ys generalizing y with
  | nil => simp [capacity, two_mul, Nat.add_assoc]
  | cons z zs ih =>
    have hy := positive y (by simp)
    have hs := List.pairwise_cons.mp sorted
    have hzy : z ≤ y := hs.1 z (by simp)
    have ht := ih z (fun t ht => positive t (by simp [ht])) hs.2
    rw [capacity_step y (z :: zs) hy]
    have hA : 2*y + 1 ≤ (y :: z :: zs).sum + y + (y :: z :: zs).length := by
      simp only [List.sum_cons,List.length_cons]
      omega
    have hB : (y+1+capacity (z :: zs)) + 1 ≤
        (y :: z :: zs).sum + y + (y :: z :: zs).length := by
      simp only [List.sum_cons,List.length_cons] at ht ⊢
      omega
    rcases le_total (2*y) (y+1+capacity (z :: zs)) with h | h
    · simpa [max_eq_right h] using hB
    · simpa [max_eq_left h] using hA

/-- If P is the exact queue capacity, then its slack u=P−Y has the
    three stated sorted-positive bounds. -/
theorem slack_bounds (y : ℕ) (ys : List ℕ)
    (positive : ∀ z ∈ y :: ys, 0 < z)
    (sorted : (y :: ys).Pairwise (fun a b => b ≤ a)) :
    let all := y :: ys
    let u := capacity all - all.sum
    all.length ≤ u ∧ u ≤ all.sum ∧ u ≤ y + all.length - 1 := by
  dsimp
  have h₁ := total_plus_count_le_capacity (y :: ys) positive
  have h₂ := capacity_le_double_total (y :: ys) positive
  have h₃ := capacity_le_total_add_largest_add_count y ys positive sorted
  simp only [List.sum_cons, List.length_cons] at h₁ h₂ h₃ ⊢
  omega

variable {V : Type*} [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

/-- The induced indegree and outdegree sum to the number of other seats. -/
theorem pool_degree_partition (T : Tournament A) (s : Finset V) {x : V}
    (hx : x ∈ s) :
    (inPool A s x).card + (outPool A s x).card = s.card - 1 := by
  have hu : inPool A s x ∪ outPool A s x = s.erase x := by
    ext y
    simp only [inPool, outPool, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hys, h⟩ | ⟨hys, h⟩)
      · exact ⟨fun e => T.irrefl x (e ▸ h), hys⟩
      · exact ⟨fun e => T.irrefl x (e ▸ h), hys⟩
    · rintro ⟨hne, hys⟩
      rcases T.complete hne with h | h
      · exact Or.inl ⟨hys, h⟩
      · exact Or.inr ⟨hys, h⟩
  have hd : Disjoint (inPool A s x) (outPool A s x) := by
    refine Finset.disjoint_left.mpr ?_
    intro y hi ho
    exact T.asymm (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp ho).2
  calc
    _ = (inPool A s x ∪ outPool A s x).card :=
      (Finset.card_union_of_disjoint hd).symm
    _ = s.card - 1 := by rw [hu, Finset.card_erase_of_mem hx]

private theorem degree_sum_transpose (s : Finset V) :
    (∑ x ∈ s, (inPool A s x).card) =
      ∑ x ∈ s, (outPool A s x).card := by
  have count : ∀ (p : V → Prop) [DecidablePred p],
      (s.filter p).card = ∑ y ∈ s, (if p y then 1 else 0 : ℕ) := by
    intro p _
    rw [← Finset.sum_filter]
    simp
  simp only [inPool, outPool, count]
  exact Finset.sum_comm

/-- Exact induced tournament degree sum in doubled form. -/
theorem pool_doubled_degree_sum (T : Tournament A) (s : Finset V) : 2 * (∑ x ∈ s, (inPool A s x).card) =
    s.card * (s.card - 1) := by
  calc
    _ = (∑ x ∈ s, (inPool A s x).card) +
        (∑ x ∈ s, (outPool A s x).card) := by
          rw [← degree_sum_transpose A s, two_mul]
    _ = ∑ x ∈ s, ((inPool A s x).card + (outPool A s x).card) :=
          (Finset.sum_add_distrib).symm
    _ = ∑ _x ∈ s, (s.card - 1) := by
          exact Finset.sum_congr rfl (fun x hx => pool_degree_partition A T s hx)
    _ = _ := by simp [Nat.mul_comm]

/-- Any induced subtournament of internal indegree at most r has order at most 2r+1. -/
theorem card_le_twice_add_one (T : Tournament A) (s : Finset V) (r : ℕ)
    (h : ∀ x ∈ s, (inPool A s x).card ≤ r) :
    s.card ≤ 2 * r + 1 := by
  have hsum : (∑ x ∈ s, (inPool A s x).card) ≤ s.card * r := by
    calc
      _ ≤ ∑ _x ∈ s, r := Finset.sum_le_sum h
      _ = _ := by simp [Nat.mul_comm]
  have hidentity := pool_doubled_degree_sum A T s
  by_contra! hn
  have hp : 0 < s.card := by omega
  have hh : 2 * r < s.card - 1 := by omega
  have hm := Nat.mul_lt_mul_of_pos_left hh hp
  have hfactor : s.card * (2 * r) = 2 * (s.card * r) := by ring
  rw [hfactor] at hm
  omega

/-- Induced tournament degree averaging gives a genuine in-star center,
    even if the host is a proper subset of a larger tournament. -/
theorem exists_in_degree_of_twice (T : Tournament A) (pool : Finset V) (y : ℕ)
    (hy : 0 < y) (seats : 2*y ≤ pool.card) :
    ∃ x ∈ pool, y ≤ (inPool A pool x).card := by
  classical
  by_contra h
  have all : ∀ x ∈ pool, (inPool A pool x).card ≤ y-1 := by
    intro x hx
    have hn : ¬ y ≤ (inPool A pool x).card := fun hd => h ⟨x,hx,hd⟩
    omega
  have hc := card_le_twice_add_one A T pool (y-1) all
  omega

/-- A bundled star with its individual leaves in a genuine compatible
    set. The center never appears among its own leaves. -/
structure StarCopy (A : V → V → Prop) (outgoing : Bool) (pool : Finset V) (y : ℕ) where
  center : V
  leaves : Finset V
  center_in : center ∈ pool
  leaves_in : leaves ⊆ pool
  center_not_leaf : center ∉ leaves
  leaf_count : leaves.card = y
  edges : ∀ v ∈ leaves, if outgoing then A center v else A v center

def StarCopy.used {outgoing : Bool} {pool : Finset V} {y : ℕ}
    (C : StarCopy A outgoing pool y) : Finset V :=
  insert C.center C.leaves

theorem StarCopy.used_card {outgoing : Bool} {pool : Finset V} {y : ℕ}
    (C : StarCopy A outgoing pool y) : (StarCopy.used A C).card = y+1 := by
  unfold StarCopy.used
  rw [Finset.card_insert_of_notMem C.center_not_leaf, C.leaf_count]

theorem StarCopy.used_subset {outgoing : Bool} {pool : Finset V} {y : ℕ}
    (C : StarCopy A outgoing pool y) : StarCopy.used A C ⊆ pool := by
  intro v hv
  rcases Finset.mem_insert.mp hv with h | h
  · exact h.symm ▸ C.center_in
  · exact C.leaves_in h

/-- Both signs embed positively in any designated 2y seats (or more). -/
theorem exists_star_of_twice (T : Tournament A) (outgoing : Bool)
    (pool : Finset V) (y : ℕ) (hy : 0 < y) (seats : 2*y ≤ pool.card) :
    Nonempty (StarCopy A outgoing pool y) := by
  have helper (B : V → V → Prop) [DecidableRel B] (TB : Tournament B) :
      ∃ x ∈ pool, ∃ Q ⊆ pool, Q.card = y ∧ x ∉ Q ∧ (∀ v ∈ Q, B v x) := by
    obtain ⟨x,hx,hd⟩ := exists_in_degree_of_twice B TB pool y hy seats
    obtain ⟨Q,hQ,hc⟩ := Finset.exists_subset_card_eq hd
    refine ⟨x,hx,Q,?_,hc,?_,?_⟩
    · intro v hv
      exact (Finset.mem_filter.mp (hQ hv)).1
    · intro hv
      exact TB.irrefl x (Finset.mem_filter.mp (hQ hv)).2
    · intro v hv
      exact (Finset.mem_filter.mp (hQ hv)).2
  cases outgoing
  · obtain ⟨x,hx,Q,hQ,hc,hn,he⟩ := helper A T
    exact ⟨⟨x,Q,hx,hQ,hn,hc,he⟩⟩
  · let B : V → V → Prop := fun x y => A y x
    letI : DecidableRel B := fun x y => ‹DecidableRel A› y x
    have TB : Tournament B := ⟨T.irrefl,fun h => T.asymm h,
      fun h => (T.complete h).symm⟩
    obtain ⟨x,hx,Q,hQ,hc,hn,he⟩ := helper B TB
    exact ⟨⟨x,Q,hx,hQ,hn,hc,he⟩⟩

/-- An actual queue execution. Its dependent seat indices record disjoint
    packing: recursive jobs use the pool with the preceding star erased. -/
inductive Packed (A : V → V → Prop) (outgoing : Bool) : Finset V → List ℕ → Prop where
  | nil (pool : Finset V) : Packed A outgoing pool []
  | step {pool : Finset V} {y : ℕ} {ys : List ℕ} (C : StarCopy A outgoing pool y) :
      Packed A outgoing (pool \ StarCopy.used A C) ys → Packed A outgoing pool (y :: ys)

theorem star_queue_pack (T : Tournament A) (outgoing : Bool) (pool : Finset V)
    (ys : List ℕ) (positive : ∀ y ∈ ys, 0 < y) (seats : capacity ys ≤ pool.card) :
    Packed A outgoing pool ys := by
  induction ys generalizing pool with
  | nil => exact .nil pool
  | cons y ys ih =>
    have hy := positive y (by simp)
    rw [capacity_step y ys hy, max_le_iff] at seats
    obtain ⟨C⟩ := exists_star_of_twice A T outgoing pool y hy seats.1
    refine .step C ?_
    apply ih (pool \ StarCopy.used A C) (fun z hz => positive z (by simp [hz]))
    rw [Finset.card_sdiff_of_subset (StarCopy.used_subset A C), StarCopy.used_card A C]
    have hh := seats.2
    omega

#print axioms Sumner.StarForest.capacity_iff_prefix
#print axioms Sumner.StarForest.total_plus_count_le_capacity
#print axioms Sumner.StarForest.capacity_le_double_total
#print axioms Sumner.StarForest.capacity_le_total_add_largest_add_count
#print axioms Sumner.StarForest.slack_bounds
#print axioms Sumner.StarForest.pool_degree_partition
#print axioms Sumner.StarForest.pool_doubled_degree_sum
#print axioms Sumner.StarForest.card_le_twice_add_one
#print axioms Sumner.StarForest.exists_in_degree_of_twice
#print axioms Sumner.StarForest.exists_star_of_twice
#print axioms Sumner.StarForest.star_queue_pack

end Sumner.StarForest
