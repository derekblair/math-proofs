import MathProofs.Erdos151.RamseySix

/-! Certified lower bounds on the number of edges. For a vertex of
degree d let M' be twice the number of edges left after removing its
closed neighborhood. Summing M' + 2d² over all vertices gives nM,
where M is twice the original number of edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G : SimpleGraph V} {S T : Finset V} {k : ℕ} {v x y w : V}

theorem rowsum_total (G : SimpleGraph V) (S : Finset V) :
    ∑ v ∈ S, rowsum G S v =
      ∑ v ∈ S, (neighborsIn G S v).card * (neighborsIn G S v).card := by
  unfold rowsum
  simp only [neighborsIn,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  simp_rw [show ∀ u, G.Adj u v ↔ G.Adj v u from fun u => G.adj_comm u v]
  rw [← sum_filter,sum_const,smul_eq_mul]

theorem Thin.line_bound (h : Thin G S k) {a b : ℕ}
    (line : ∀ v ∈ S, a * (neighborsIn G S v).card + b ≤
      mass G (dual G S v) + 2 * ((neighborsIn G S v).card * (neighborsIn G S v).card)) :
    S.card * b ≤ (S.card - a) * mass G S := by
  have p := sum_le_sum line
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← mul_sum,
    ← rowsum_total] at p
  have eq := sum_congr (s₁ := S) rfl (fun _ m => h.mass_split m)
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at eq
  rw [Nat.sub_mul]
  unfold mass at *
  omega

def cutoff (k : ℕ) : ℕ := [1,3,6,9,14,18,24,30,37,44].getD k 0

/-- Each triple gives a lower bound on edges and a supporting line
for the sum over vertex deletions. The final entry excludes the
cutoff size, except at k = 5 where the separate proof applies. The 14-vertex entry
at k = 5 uses the neighborhood argument below. -/
def coefficients : ℕ → List (ℕ × ℕ × ℕ)
  | 1 => [(0,0,0), (0,0,0), (1,0,2), (2,0,5)]
  | 2 => [(0,0,0), (0,0,0), (0,0,0), (1,0,2), (2,0,4), (5,0,10), (7,0,14)]
  | 3 => [(0,0,0), (0,0,0), (0,0,0), (0,0,0), (1,0,2), (2,0,4), (3,0,6),
      (6,0,12), (10,1,16), (18,8,4)]
  | 4 => [(0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (1,0,2), (2,0,4),
      (3,0,6), (4,0,8), (7,0,14), (10,0,20), (15,1,26), (20,1,35), (26,0,52),
      (29,0,58)]
  | 5 => [(0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (1,0,2),
      (2,0,4), (3,0,6), (4,0,8), (5,0,10), (8,0,16), (11,0,22), (15,1,26),
      (20,0,0), (25,1,45), (31,3,49), (38,6,48)]
  | 6 => [(0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
      (1,0,2), (2,0,4), (3,0,6), (4,0,8), (5,0,10), (6,0,12), (9,0,18),
      (12,0,24), (15,0,30), (20,1,36), (24,1,44), (30,1,55), (36,3,59), (42,2,74),
      (49,4,78), (57,4,92), (66,7,91), (120,23,10)]
  | 7 => [(0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
      (0,0,0), (1,0,2), (2,0,4), (3,0,6), (4,0,8), (5,0,10), (6,0,12),
      (7,0,14), (10,0,20), (13,0,26), (16,0,32), (20,1,36), (24,0,48), (29,1,54),
      (34,1,63), (40,4,64), (46,1,87), (54,5,84), (61,6,92), (69,9,89), (77,7,113),
      (86,6,134), (97,10,126), (135,29,9)]
  | 8 => [(0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
      (0,0,0), (0,0,0), (1,0,2), (2,0,4), (3,0,6), (4,0,8), (5,0,10),
      (6,0,12), (7,0,14), (8,0,16), (11,0,22), (14,0,28), (17,0,34), (20,0,40),
      (25,1,46), (29,1,54), (33,0,66), (39,1,73), (45,4,74), (50,1,95), (57,4,96),
      (64,5,104), (71,1,136), (80,4,138), (89,6,142), (98,6,158), (108,9,156), (118,10,166),
      (129,13,161), (140,12,186), (222,36,12)]
  | 9 => [(0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0),
      (0,0,0), (0,0,0), (0,0,0), (1,0,2), (2,0,4), (3,0,6), (4,0,8),
      (5,0,10), (6,0,12), (7,0,14), (8,0,16), (9,0,18), (12,0,24), (15,0,30),
      (18,0,36), (21,0,42), (25,1,46), (29,0,58), (34,1,64), (38,1,72), (43,1,81),
      (49,1,93), (55,1,105), (62,4,106), (68,7,104), (75,4,130), (82,5,138), (91,7,143),
      (99,7,157), (107,3,195), (118,7,190), (128,6,214), (139,8,220), (150,9,231), (162,10,244),
      (174,10,264), (187,13,260), (242,43,11)]
  | _ => []

def entry (k n : ℕ) : ℕ × ℕ × ℕ := (coefficients k).getD n (0,0,0)

def edgeFloor (k n : ℕ) : ℕ := (entry k n).1

def checkLine (k n : ℕ) : Bool :=
  let a := (entry k n).2.1
  let b := (entry k n).2.2
  decide (edgeFloor k n = 0) ||
    (decide ((n - a) * (2 * (edgeFloor k n - 1)) < n * b) &&
    (List.range (k + 1)).all fun d =>
      let q := n - (d + 1)
      decide (cutoff (k - 1) ≤ q ∨
        a * d + b ≤ 2 * edgeFloor (k - 1) q + 2 * (d * d)))

def checkRow (k : ℕ) : Bool :=
  ((List.range (cutoff k)).all fun n => decide (k = 5 ∧ n = 14) || checkLine k n) &&
  (decide (k = 5) || (checkLine k (cutoff k) &&
    decide (cutoff k * k < 2 * edgeFloor k (cutoff k))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem rows_checked {k : ℕ} (lo : 1 ≤ k) (hi : k ≤ 9) : checkRow k = true := by
  interval_cases k <;> decide +kernel

def EdgeBounds (V : Type*) (k : ℕ) : Prop :=
  ∀ {G : SimpleGraph V} {S : Finset V}, Thin G S k →
    S.card < cutoff k ∧ 2 * edgeFloor k S.card ≤ mass G S

theorem Thin.certified [Fintype V] (h : Thin G S (k + 1)) (prev : EdgeBounds V k)
    (ok : checkLine (k + 1) S.card = true) :
    2 * edgeFloor (k + 1) S.card ≤ mass G S := by
  simp only [checkLine,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,List.mem_range,Nat.add_sub_cancel] at ok
  rcases ok with trivial|⟨strict,lines⟩
  · rw [trivial]
    omega
  let a := (entry (k + 1) S.card).2.1
  let b := (entry (k + 1) S.card).2.2
  have le : S.card * b ≤ (S.card - a) * mass G S := by
    apply h.line_bound
    intro v m
    have l := lines (neighborsIn G S v).card (by have := h.deg m; omega)
    rw [show S.card - ((neighborsIn G S v).card + 1) = (dual G S v).card from
      by have := dual_size (G := G) m; omega] at l
    obtain ⟨sz,lb⟩ := prev (h.away m)
    exact (l.resolve_left (not_le.mpr sz)).trans (Nat.add_le_add_right lb _)
  by_contra! low
  obtain ⟨e,eq⟩ := mass_even G S
  have bad : mass G S ≤ 2 * (edgeFloor (k + 1) S.card - 1) := by omega
  exact (not_le.mpr strict) (le.trans (Nat.mul_le_mul_left _ bad))

/-- At 19 edges a vertex has degree at most two. Degree zero or one
leaves too many edges after deletion. In degree two the two neighbors
can be taken with four independent vertices outside their neighborhoods. -/
theorem Thin.fourteen [Fintype V] (h : Thin G S 5) (n : S.card = 14)
    (prev : EdgeBounds V 4) : 40 ≤ mass G S := by
  by_contra! small
  obtain ⟨_,eq⟩ := mass_even G S
  have near : ∃ v ∈ S, (neighborsIn G S v).card ≤ 2 := by
    by_contra! none
    have t := sum_le_sum (fun x u => Nat.succ_le_of_lt (none x u))
    rw [sum_const,smul_eq_mul,n] at t
    unfold mass at small
    omega
  obtain ⟨v,m,d⟩ := near
  have sz := dual_size (G := G) m
  have lb := (prev (h.away m)).2
  have r := h.mass_split m
  have cases : (dual G S v).card = 11 ∨ (dual G S v).card = 12 ∨
      (dual G S v).card = 13 := by omega
  rcases cases with t|t|t
  · rw [t] at lb
    change 30 ≤ mass G (dual G S v) at lb
    have bound := (h.distant_cap m (by omega : (neighborsIn G S v).card = 2)
      (by decide : 5 = 3 + 2)).excludes (ramsey_four _)
    have := h.distant_count m
    omega
  · rw [t] at lb
    change 40 ≤ mass G (dual G S v) at lb
    omega
  · rw [t] at lb
    change 52 ≤ mass G (dual G S v) at lb
    omega

theorem edge_bounds [Fintype V] (k : ℕ) (hi : k ≤ 9) : EdgeBounds V k := by
  induction k with
  | zero =>
    intro G S h
    have z : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v m
      have ind : Independent G {v} := by
        intro x y a b e
        exact e.ne ((mem_singleton.mp a).trans (mem_singleton.mp b).symm)
      have p := h.cap _ (singleton_subset_iff.mpr m) ind
      rw [card_singleton] at p
      omega
    rw [z,card_empty]
    exact ⟨by decide,Nat.zero_le _⟩
  | succ k ih =>
    have prev : EdgeBounds V k := ih (by omega)
    have row := rows_checked (by omega) hi
    simp only [checkRow,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.mem_range,
      decide_eq_true_eq] at row
    intro G S h
    have sz : S.card < cutoff (k + 1) := by
      rcases row.2 with eq|⟨ok,high⟩
      · have e : k = 4 := by omega
        subst k
        exact h.excludes (ramsey_six S)
      by_contra! big
      obtain ⟨T,i,n⟩ := exists_subset_card_eq big
      have r := h.restrict i
      rw [← n] at ok high
      have le := r.certified prev ok
      have up := r.outside (empty_subset T)
      simp only [card_empty,zero_mul,add_zero,sum_empty] at up
      omega
    refine ⟨sz,?_⟩
    rcases row.1 _ sz with special|check
    · have eq : k = 4 := by omega
      subst k
      have n : S.card = 14 := special.2
      rw [n]
      exact h.fourteen n prev
    exact h.certified prev check

theorem ramsey_counting [Fintype V] (S : Finset V) (k : ℕ) (hi : k ≤ 9) :
    RamseyOn S (cutoff k) (k + 1) := by
  apply ramsey_of_saturated
  intro F U n sat
  exact (edge_bounds k hi sat.toThin).1.ne n

theorem ramsey_seven [Fintype V] (S : Finset V) : RamseyOn S 24 7 :=
  ramsey_counting S 6 (by decide)

theorem ramsey_eight_counting [Fintype V] (S : Finset V) : RamseyOn S 30 8 :=
  ramsey_counting S 7 (by decide)

theorem ramsey_nine [Fintype V] (S : Finset V) : RamseyOn S 37 9 :=
  ramsey_counting S 8 (by decide)

theorem ramsey_ten44 [Fintype V] (S : Finset V) : RamseyOn S 44 10 :=
  ramsey_counting S 9 (by decide)

theorem ramsey_ten_counting [Fintype V] (S : Finset V) : RamseyOn S 45 10 := by
  apply ramsey_of_saturated (k := 9)
  intro F U n h
  have := h.toThin.excludes (ramsey_ten44 U)
  omega

end Erdos151
