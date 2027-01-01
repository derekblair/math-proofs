import MathProofs.Erdos151.RamseyWindow112

/-! The two marked windows, the unmarked window at 26/76 and
the inner slope-seven window for the tied 19/41 branch. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Select113
open Window94 Quiet111

abbrev Floors := SixFloor 19 37 ∧ SixFloor 20 44 ∧ SixFloor 21 51

def cuts66 : List (ℕ × ℕ) :=
  [(4,44),(5,37),(5,38),(5,39),(6,30),(6,31),(6,32)]

def cuts76 := strictEarly ++ strictLate

def cuts41 : List (ℕ × ℕ) :=
  [(3,25),(3,26),(3,27),(4,20),(4,21),(4,22),(4,23),(5,15),(5,16),(5,17),(5,18)]

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}

private theorem window {k a b : ℕ} {cuts : List (ℕ × ℕ)} (h : Thin G S k)
    (lt : (S.card-a)*mass G S < S.card*b)
    (check : ∀ x ∈ S, ∀ c, mass G (dual G S x) = 2*c →
      score G S x < b + a*(neighborsIn G S x).card → ((neighborsIn G S x).card,c) ∈ cuts) :
    Minimum G S a cuts := by
  let rank := fun x => score G S x + (a*k - a*(neighborsIn G S x).card)
  have pos : 0 < S.card := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at lt; omega)
  obtain ⟨x,i,least⟩ := exists_min_image S rank (card_pos.mp pos)
  have best (y) (j : y ∈ S) : score G S x + a*(neighborsIn G S y).card ≤
      score G S y + a*(neighborsIn G S x).card := by
    have le := least y j
    unfold rank at le
    have := Nat.mul_le_mul_left a (h.deg i)
    have := Nat.mul_le_mul_left a (h.deg j)
    omega
  obtain ⟨c,eq⟩ := mass_even G (dual G S x)
  refine ⟨x,i,c,check x i c eq ?_,eq,best⟩
  by_contra! high
  apply (not_le.mpr lt) (h.line_bound ?_)
  intro y j
  have := best y j
  change _ ≤ score G S y
  omega

private theorem cases66 {d c : ℕ} (cap : d ≤ 7) (row : 132 ≤ 2*c + 2*(d*7))
    (low : 2*c + 2*(d*d) < 90 + 8*d)
    (p0 : d = 7 → 24 ≤ c) (p1 : d = 6 → 30 ≤ c) (p2 : d = 5 → 37 ≤ c) (p3 : d = 4 → 44 ≤ c) (p4 : d = 3 → 49 ≤ c) :
    (d,c) ∈ cuts66 := by
  interval_cases d <;> simp [cuts66] at * <;> omega

theorem at66 (floors : SixFloor 19 37 ∧ SixFloor 20 44)
    (h : Thin G S 7) (n : S.card = 25) (m : mass G S = 132) :
    Minimum G S 8 cuts66 := by
  apply window (b := 90) h (by rw [n,m]; decide)
  intro x i c eq low
  have := dual_size (G := G) i
  have small := h.away i
  have bound := (edge_bounds 6 (by decide) small).2
  have := h.mass_split i
  have := h.rowsum_le x
  rw [score,eq] at low
  apply cases66 (h.deg i) (by omega) low
  · intro d
    rw [show (dual G S x).card = 17 by omega,eq] at bound
    change 2 * 24 ≤ 2*c at bound
    omega
  · intro d
    rw [show (dual G S x).card = 18 by omega,eq] at bound
    change 2 * 30 ≤ 2*c at bound
    omega
  · intro d
    have := floors.1 small (by omega)
    omega
  · intro d
    have := floors.2 small (by omega)
    omega
  · intro d
    rw [show (dual G S x).card = 21 by omega,eq] at bound
    change 2 * 49 ≤ 2*c at bound
    omega

private theorem cases76 {d c : ℕ} (cap : d ≤ 7) (row : 152 ≤ 2*c + 2*(d*7))
    (low : 2*c + 2*(d*d) < 94 + 10*d)
    (p0 : d = 7 → 30 ≤ c) (p1 : d = 6 → 37 ≤ c) (p2 : d = 5 → 44 ≤ c) (p3 : d = 4 → 51 ≤ c) :
    (d,c) ∈ cuts76 := by
  interval_cases d <;> simp [cuts76,strictEarly,strictLate] at * <;> omega

theorem at76 (floors : Floors)
    (h : Thin G S 7) (n : S.card = 26) (m : mass G S = 152) :
    Minimum G S 10 cuts76 := by
  apply window (b := 94) h (by rw [n,m]; decide)
  intro x i c eq low
  have := dual_size (G := G) i
  have small := h.away i
  have bound := (edge_bounds 6 (by decide) small).2
  have := h.mass_split i
  have := h.rowsum_le x
  rw [score,eq] at low
  apply cases76 (h.deg i) (by omega) low
  · intro d
    rw [show (dual G S x).card = 18 by omega,eq] at bound
    change 2 * 30 ≤ 2*c at bound
    omega
  · intro d
    have := floors.1 small (by omega)
    omega
  · intro d
    have := floors.2.1 small (by omega)
    omega
  · intro d
    have := floors.2.2 small (by omega)
    omega

private theorem cases41 {d c : ℕ} (cap : d ≤ 6) (row : 82 ≤ 2*c + 2*(d*6))
    (low : 2*c + 2*(d*d) < 52 + 7*d)
    (p0 : d = 6 → 11 ≤ c) (p1 : d = 5 → 15 ≤ c) (p2 : d = 4 → 20 ≤ c) (p3 : d = 3 → 25 ≤ c) (p4 : d = 2 → 31 ≤ c) :
    (d,c) ∈ cuts41 := by
  interval_cases d <;> simp [cuts41] at * <;> omega

theorem at41
    (h : Thin G S 6) (n : S.card = 19) (m : mass G S = 82) :
    Minimum G S 7 cuts41 := by
  apply window (b := 52) h (by rw [n,m]; decide)
  intro x i c eq low
  have := dual_size (G := G) i
  have small := h.away i
  have bound := (edge_bounds 5 (by decide) small).2
  have := h.mass_split i
  have := h.rowsum_le x
  rw [score,eq] at low
  apply cases41 (h.deg i) (by omega) low
  · intro d
    rw [show (dual G S x).card = 12 by omega,eq] at bound
    change 2 * 11 ≤ 2*c at bound
    omega
  · intro d
    rw [show (dual G S x).card = 13 by omega,eq] at bound
    change 2 * 15 ≤ 2*c at bound
    omega
  · intro d
    rw [show (dual G S x).card = 14 by omega,eq] at bound
    change 2 * 20 ≤ 2*c at bound
    omega
  · intro d
    rw [show (dual G S x).card = 15 by omega,eq] at bound
    change 2 * 25 ≤ 2*c at bound
    omega
  · intro d
    rw [show (dual G S x).card = 16 by omega,eq] at bound
    change 2 * 31 ≤ 2*c at bound
    omega

end Erdos151.Select113
