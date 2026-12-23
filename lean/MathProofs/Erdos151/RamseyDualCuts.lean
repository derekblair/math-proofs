import MathProofs.Erdos151.RamseyFloorLift
import MathProofs.Erdos151.RamseyFifty

/-! Two overlapping families of tight deletions at 120 edges.
A second family at order 26 also weakens the sufficient floor at 21. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

def cutFloor (k q : ℕ) : ℕ :=
  if k = 6 ∧ q = 20 then 43 else if k = 6 ∧ q = 21 then 50
  else if k = 7 ∧ q = 26 then 70
  else if k = 7 ∧ q = 27 then 79
  else if k = 7 ∧ q = 28 then 88 else if k = 7 ∧ q = 29 then 98 else edgeFloor k q

variable {V : Type*} {G : SimpleGraph V} {S : Finset V}

def cutsAt (G : SimpleGraph V) (S : Finset V) (k : ℕ) (orders : List ℕ) :=
  S.filter fun v => (dual G S v).card ∈ orders ∧
    mass G (dual G S v) = 2 * cutFloor k (dual G S v).card

variable [Fintype V]

theorem Thin.six_cut_floor (h : Thin G S 6) :
    2 * cutFloor 6 S.card ≤ mass G S := by
  by_cases a : S.card = 20
  · rw [a]
    exact h.fortythree_edges a
  by_cases b : S.card = 21
  · rw [b]
    exact h.fifty_edges b
  simpa [cutFloor,a,b] using (edge_bounds 6 (by decide) h).2

theorem Thin.raise_floor {k n e : ℕ} (h : Thin G S (k + 1)) (size : S.card = n)
    (f : ℕ → ℕ) (floor : ∀ v ∈ S, 2 * f (dual G S v).card ≤ mass G (dual G S v))
    (a b : ℕ) (hi : k ≤ 9) (score : (n - a) * (2 * (e - 1)) < n * b)
    (line : ∀ d ≤ k + 1, n - (d + 1) < cutoff k →
      a * d + b ≤ 2 * f (n - (d + 1)) + 2 * (d * d)) : 2 * e ≤ mass G S := by
  have l := h.line_bound (a := a) (b := b) (by
    intro v m
    have eq : n - ((neighborsIn G S v).card + 1) = (dual G S v).card := by
      have := dual_size (G := G) m
      omega
    have t := line _ (h.deg m) (eq.symm ▸ (edge_bounds k hi (h.away m)).1)
    rw [eq] at t
    exact t.trans (Nat.add_le_add_right (floor v m) _))
  rw [size] at l
  obtain ⟨_,ev⟩ := mass_even G S
  by_contra! small
  exact (not_lt_of_ge (l.trans (Nat.mul_le_mul_left _ (by omega)))) score

theorem Thin.edges27 (h : Thin G S 7) (n : S.card = 27) : 158 ≤ mass G S :=
  h.raise_floor (e := 79) n (cutFloor 6) (fun _ u => (h.away u).six_cut_floor)
    8 110 (by decide) (by decide) (by decide +kernel)

theorem Thin.edges28 (h : Thin G S 7) (n : S.card = 28) : 176 ≤ mass G S :=
  h.raise_floor (e := 88) n (cutFloor 6) (fun _ u => (h.away u).six_cut_floor)
    12 100 (by decide) (by decide) (by decide +kernel)

theorem Thin.edges29 (h : Thin G S 7) (n : S.card = 29) : 196 ≤ mass G S :=
  h.raise_floor (e := 98) n (cutFloor 6) (fun _ u => (h.away u).six_cut_floor)
    12 114 (by decide) (by decide) (by decide +kernel)

theorem Thin.seven_cut_floor (h : Thin G S 7) :
    2 * cutFloor 7 S.card ≤ mass G S := by
  by_cases a : S.card = 26
  · rw [a]
    exact h.seventy_edges a
  by_cases b : S.card = 27
  · rw [b]
    exact h.edges27 b
  by_cases c : S.card = 28
  · rw [c]
    exact h.edges28 c
  by_cases d : S.card = 29
  · rw [d]
    exact h.edges29 d
  simpa [cutFloor,a,b,c,d] using (edge_bounds 7 (by decide) h).2

theorem Thin.edges33 (h : Thin G S 8) (n : S.card = 33) : 218 ≤ mass G S :=
  h.raise_floor (e := 109) n (cutFloor 7) (fun _ u => (h.away u).seven_cut_floor)
    8 164 (by decide) (by decide) (by decide +kernel)

theorem Thin.edges35 (h : Thin G S 8) (n : S.card = 35) : 262 ≤ mass G S :=
  h.raise_floor (e := 131) n (cutFloor 7) (fun _ u => (h.away u).seven_cut_floor)
    12 172 (by decide) (by decide) (by decide +kernel)

theorem Thin.edges36 (h : Thin G S 8) (n : S.card = 36) : 286 ≤ mass G S :=
  h.raise_floor (e := 143) n (cutFloor 7) (fun _ u => (h.away u).seven_cut_floor)
    12 190 (by decide) (by decide) (by decide +kernel)

theorem Thin.count_cuts {k n m r : ℕ} (h : Thin G S (k + 1))
    (size : S.card = n) (total : mass G S = m) (a b : ℕ) (hi : k ≤ 9)
    (floor : ∀ v ∈ S, 2 * cutFloor k (dual G S v).card ≤ mass G (dual G S v))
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
    have lb := floor v u
    obtain ⟨_,ev⟩ := mass_even G (dual G S v)
    unfold good
    by_cases t : (dual G S v).card ∈ orders
    · simp only [t,true_and,ite_true] at l ⊢
      split <;> omega
    · simp only [t,false_and,ite_false] at l ⊢
      omega
  have p := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ← mul_sum,← mul_sum,← rowsum_total,← sum_filter,sum_const,smul_eq_mul] at p
  have eq := sum_congr (s₁ := S) rfl (fun _ u => h.mass_split u)
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at eq
  rw [← size,← total,Nat.sub_mul] at score
  change r ≤ (S.filter good).card
  unfold mass at *
  dsimp only [good] at *
  omega

theorem Thin.cuts26 (h : Thin G S 7) (n : S.card = 26) (m : mass G S = 140) :
    14 ≤ (cutsAt G S 6 [19,20]).card ∧ 4 ≤ (cutsAt G S 6 [20]).card :=
  ⟨h.count_cuts n m 8 98 (by decide) (fun _ u => (h.away u).six_cut_floor)
     (by decide) (by decide +kernel),
   h.count_cuts n m 6 108 (by decide) (fun _ u => (h.away u).six_cut_floor)
     (by decide) (by decide +kernel)⟩

theorem Thin.cuts25 (h : Thin G S 7) (n : S.card = 25) (m : mass G S = 122) :
    16 ≤ (cutsAt G S 6 [19]).card :=
  h.count_cuts n m 6 94 (by decide) (fun _ u => (h.away u).six_cut_floor)
     (by decide) (by decide +kernel)

theorem Thin.cuts120 (h : Thin G S 8) (n : S.card = 34) (m : mass G S = 240) :
    12 ≤ (cutsAt G S 7 [25,26]).card ∧ 10 ≤ (cutsAt G S 7 [26]).card :=
  ⟨h.count_cuts n m 12 156 (by decide) (fun _ u => (h.away u).seven_cut_floor)
     (by decide) (by decide +kernel),
   h.count_cuts n m 10 170 (by decide) (fun _ u => (h.away u).seven_cut_floor)
     (by decide) (by decide +kernel)⟩

end Erdos151
