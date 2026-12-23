import MathProofs.Erdos151.RamseyFloorLift

/-! Two overlapping families of tight deletions at 120 edges.
A second family at order 26 also weakens the sufficient floor at 21. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

def cutFloor (k q : ℕ) : ℕ :=
  if k = 6 ∧ q = 20 then 43 else if k = 7 ∧ q = 26 then 70
  else if k = 7 ∧ q = 27 then 78 else edgeFloor k q

variable {V : Type*} {G : SimpleGraph V} {S : Finset V}

def cutsAt (G : SimpleGraph V) (S : Finset V) (k : ℕ) (orders : List ℕ) :=
  S.filter fun v => (dual G S v).card ∈ orders ∧
    mass G (dual G S v) = 2 * cutFloor k (dual G S v).card

variable [Fintype V]

theorem Thin.cut_floor {k : ℕ} (h : Thin G S k) (hi : k ≤ 9) :
    2 * cutFloor k S.card ≤ mass G S := by
  unfold cutFloor
  split_ifs with x y z
  · obtain ⟨rfl,n⟩ := x
    exact h.fortythree_edges n
  · obtain ⟨rfl,n⟩ := y
    exact h.seventy_edges n
  · obtain ⟨rfl,n⟩ := z
    exact h.seventyeight_edges n
  · exact (edge_bounds k hi h).2

theorem Thin.count_cuts {k n m r : ℕ} (h : Thin G S (k + 1))
    (size : S.card = n) (total : mass G S = m) (a b : ℕ) (hi : k ≤ 9)
    {orders : List ℕ} (score : (n - a) * m + 2 * r ≤ n * b + 1)
    (line : ∀ d ≤ k + 1, n - (d + 1) < cutoff k →
      a * d + b ≤ 2 * cutFloor k (n - (d + 1)) + 2 * (d * d) +
        if n - (d + 1) ∈ orders then 2 else 0) :
    r ≤ (cutsAt G S k orders).card := by
  let good := fun v => (dual G S v).card ∈ orders ∧
    mass G (dual G S v) = 2 * cutFloor k (dual G S v).card
  have each (v) (u : v ∈ S) : a * (neighborsIn G S v).card + b ≤
      mass G (dual G S v) + 2 * ((neighborsIn G S v).card * (neighborsIn G S v).card) +
        if good v then 2 else 0 := by
    have eq : n - ((neighborsIn G S v).card + 1) = (dual G S v).card := by
      have := dual_size (G := G) u
      omega
    have l := line _ (h.deg u) (eq.symm ▸ (edge_bounds k hi (h.away u)).1)
    rw [eq] at l
    have lb := (h.away u).cut_floor hi
    obtain ⟨_,ev⟩ := mass_even G (dual G S v)
    unfold good
    split_ifs at l ⊢ <;> omega
  have p := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ← mul_sum,← mul_sum,← rowsum_total,← sum_filter,sum_const,smul_eq_mul] at p
  have eq := sum_congr (s₁ := S) rfl (fun _ u => h.mass_split u)
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at eq
  rw [← size,← total,Nat.sub_mul] at score
  change r ≤ (S.filter good).card
  unfold mass at *
  omega

theorem Thin.cuts26 (h : Thin G S 7) (n : S.card = 26) (m : mass G S = 140) :
    14 ≤ (cutsAt G S 6 [19,20]).card ∧ 4 ≤ (cutsAt G S 6 [20,21]).card :=
  ⟨h.count_cuts n m 8 98 (by decide) (by decide) (by decide +kernel),
   h.count_cuts n m 6 108 (by decide) (by decide) (by decide +kernel)⟩

theorem Thin.cuts27 (h : Thin G S 7) (n : S.card = 27) (m : mass G S = 156) :
    8 ≤ (cutsAt G S 6 [20]).card ∧ 24 ≤ (cutsAt G S 6 [20,21]).card :=
  ⟨h.count_cuts n m 11 93 (by decide) (by decide) (by decide +kernel),
   h.count_cuts n m 10 100 (by decide) (by decide) (by decide +kernel)⟩

theorem Thin.cuts25 (h : Thin G S 7) (n : S.card = 25) (m : mass G S = 122) :
    16 ≤ (cutsAt G S 6 [19]).card :=
  h.count_cuts n m 6 94 (by decide) (by decide) (by decide +kernel)

theorem Thin.cuts120 (h : Thin G S 8) (n : S.card = 34) (m : mass G S = 240) :
    12 ≤ (cutsAt G S 7 [25,26]).card ∧ 10 ≤ (cutsAt G S 7 [26,27]).card :=
  ⟨h.count_cuts n m 12 156 (by decide) (by decide) (by decide +kernel),
   h.count_cuts n m 10 170 (by decide) (by decide) (by decide +kernel)⟩

end Erdos151
