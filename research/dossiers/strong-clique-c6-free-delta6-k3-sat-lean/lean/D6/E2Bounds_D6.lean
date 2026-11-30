module

public import D6.E2Bounds_r10_12
public import D6.E2Bounds_r9_043

/-!
# D6.E2Bounds_D6

Unified `(e2)` and `(e2-r9)` bounds, `r₀ = 9` profile-cap dispatch
`c6free_r9_profile_bounds`, and the 73-cell `C6Free` case table `casesD6C6`.
-/

namespace D6

open scoped Classical
open SimpleGraph Finset

@[expose] public section

def maxO_r9_d6 (k11 k10 k01 : ℕ) : ℕ :=
  if k11 = 0 ∧ k10 = 4 ∧ k01 = 3 then 5
  else if k11 = 0 ∧ k10 = 5 ∧ k01 = 2 then 4
  else if k11 = 1 ∧ k10 = 4 ∧ k01 = 2 then 3
  else if k11 = 1 ∧ k10 = 3 ∧ k01 = 3 then 2
  else if k11 = 2 ∧ k10 = 3 ∧ k01 = 2 then 1
  else 0

theorem c6free_r9_profile_bounds (w : ProfileSortedWitness 6 21) (hC6 : C6Free w.G')
    (hr9 : w.r₀ = 9) (hk_ord : w.k01 ≤ w.k10) :
    (w.k11, w.k10, w.k01) ∈ profiles6 9 ∧
    w.n' - 9 ≤ maxO_r9_d6 w.k11 w.k10 w.k01 := by
  have hmem : (w.k11, w.k10, w.k01) ∈ profiles6 9 := by
    rw [mem_profiles6_iff (by omega)]
    refine ⟨?_, ?_, ?_, hk_ord⟩
    · have := w.hk_sum; omega
    · have := w.hk_deg0; omega
    · have := w.hk_deg1; omega
  have hO_card : w.n' - 9 = (O_set w.toReducedWitness).card := by
    rw [O_set_card]; change w.n' - 9 = w.n' - w.r₀; rw [hr9]
  refine ⟨hmem, ?_⟩
  rw [hO_card]
  have hp := hmem
  rw [mem_profiles6_iff (by omega)] at hp
  rcases hp with ⟨hsum, hd0, hd1, hord⟩
  rcases (by omega :
      (w.k11 = 0 ∧ w.k10 = 4 ∧ w.k01 = 3) ∨
      (w.k11 = 0 ∧ w.k10 = 5 ∧ w.k01 = 2) ∨
      (w.k11 = 1 ∧ w.k10 = 4 ∧ w.k01 = 2) ∨
      (w.k11 = 1 ∧ w.k10 = 3 ∧ w.k01 = 3) ∨
      (w.k11 = 2 ∧ w.k10 = 3 ∧ w.k01 = 2) ∨
      (w.k11 = 3 ∧ w.k10 = 2 ∧ w.k01 = 2)) with
    ⟨h11, h10, h01⟩ | ⟨h11, h10, h01⟩ | ⟨h11, h10, h01⟩ |
    ⟨h11, h10, h01⟩ | ⟨h11, h10, h01⟩ | ⟨h11, h10, h01⟩
  · have hle := e2_r9_043 w hC6 hr9 h11 h10 h01
    simp [maxO_r9_d6, h11, h10, h01]; exact hle
  · have hle := e2_r9_052 w hC6 hr9 h11 h10 h01
    simp [maxO_r9_d6, h11, h10, h01]; exact hle
  · have hle := e2_r9_142 w hC6 hr9 h11 h10 h01
    simp [maxO_r9_d6, h11, h10, h01]; exact hle
  · have hle := e2_r9_133 w hC6 hr9 h11 h10 h01
    simp [maxO_r9_d6, h11, h10, h01]; exact hle
  · have hle := e2_r9_232 w hC6 hr9 h11 h10 h01
    simp [maxO_r9_d6, h11, h10, h01]; exact hle
  · have h0 := e2_r9_322 w hC6 hr9 h11 h10 h01
    simp [maxO_r9_d6, h11, h10, h01]; exact Finset.card_eq_zero.mp h0

def casesD6C6 : List (ℕ × ℕ) :=
  ((List.range 16).map fun i => (7 + i, 6)) ++
  ((List.range 20).map fun i => (7 + i, 7)) ++
  ((List.range 23).map fun i => (8 + i, 8)) ++
  ((List.range 6).map fun i => (9 + i, 9)) ++
  ((List.range 3).map fun i => (10 + i, 10)) ++
  ((List.range 3).map fun i => (11 + i, 11)) ++
  ((List.range 2).map fun i => (12 + i, 12))

theorem casesD6C6_length : casesD6C6.length = 73 := by
  simp [casesD6C6]

theorem mem_casesD6C6_iff (n r0 : ℕ) :
    (n, r0) ∈ casesD6C6 ↔
      (r0 = 6 ∧ 7 ≤ n ∧ n ≤ 22) ∨
      (r0 = 7 ∧ 7 ≤ n ∧ n ≤ 26) ∨
      (r0 = 8 ∧ 8 ≤ n ∧ n ≤ 30) ∨
      (r0 = 9 ∧ 9 ≤ n ∧ n ≤ 14) ∨
      (r0 = 10 ∧ 10 ≤ n ∧ n ≤ 12) ∨
      (r0 = 11 ∧ 11 ≤ n ∧ n ≤ 13) ∨
      (r0 = 12 ∧ 12 ≤ n ∧ n ≤ 13) := by
  unfold casesD6C6
  simp only [List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ((((((⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2⟩) | ⟨i, hi, h1, h2⟩) |
      ⟨i, hi, h1, h2⟩) | ⟨i, hi, h1, h2⟩) | ⟨i, hi, h1, h2⟩) | ⟨i, hi, h1, h2⟩) <;>
      omega
  · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ |
            ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)
    · left; left; left; left; left; left; exact ⟨n - 7, by omega, by omega, rfl⟩
    · left; left; left; left; left; right; exact ⟨n - 7, by omega, by omega, rfl⟩
    · left; left; left; left; right; exact ⟨n - 8, by omega, by omega, rfl⟩
    · left; left; left; right; exact ⟨n - 9, by omega, by omega, rfl⟩
    · left; left; right; exact ⟨n - 10, by omega, by omega, rfl⟩
    · left; right; exact ⟨n - 11, by omega, by omega, rfl⟩
    · right; exact ⟨n - 12, by omega, by omega, rfl⟩

theorem c6free_e2_bounds_d6 (w : ProfileSortedWitness 6 21) (hC6 : C6Free w.G')
    (hk_ord : w.k01 ≤ w.k10)
    (hgen : (w.r₀ = 6 ∧ 7 ≤ w.n' ∧ w.n' ≤ 22) ∨
            (w.r₀ = 7 ∧ 7 ≤ w.n' ∧ w.n' ≤ 26) ∨
            (w.r₀ = 8 ∧ 8 ≤ w.n' ∧ w.n' ≤ 30) ∨
            w.r₀ = 9 ∨ w.r₀ = 10 ∨ w.r₀ = 11 ∨ w.r₀ = 12) :
    (w.n', w.r₀) ∈ casesD6C6 ∧
    (w.r₀ = 9 → (w.k11, w.k10, w.k01) ∈ profiles6 9 ∧ w.n' - 9 ≤ maxO_r9_d6 w.k11 w.k10 w.k01) ∧
    (w.r₀ = 10 → 2 ≤ w.k11 → w.n' = 10) := by
  have hr₀_le := w.hr₀_le_n'
  have hO_card := O_set_card w.toReducedWitness
  have hr9_cap : w.r₀ = 9 → (w.k11, w.k10, w.k01) ∈ profiles6 9 ∧
      w.n' - 9 ≤ maxO_r9_d6 w.k11 w.k10 w.k01 :=
    fun hr9 => c6free_r9_profile_bounds w hC6 hr9 hk_ord
  have hr10_k11 : w.r₀ = 10 → 2 ≤ w.k11 → w.n' = 10 := fun hr10 hk2 => by
    have h0 := e2_O_empty_r10_k11_ge2 w hC6 hr10 hk2
    change (O_set w.toReducedWitness).card = w.n' - w.r₀ at hO_card
    omega
  refine ⟨?_, hr9_cap, hr10_k11⟩
  rw [mem_casesD6C6_iff]
  rcases hgen with h6 | h7 | h8 | hr9 | hr10 | hr11 | hr12
  · exact Or.inl h6
  · exact Or.inr (Or.inl h7)
  · exact Or.inr (Or.inr (Or.inl h8))
  · have hc := (hr9_cap hr9).2
    have hmax : maxO_r9_d6 w.k11 w.k10 w.k01 ≤ 5 := by
      unfold maxO_r9_d6; split_ifs <;> omega
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hr9, by omega, by omega⟩)))
  · have hle2 := e2_O_le_two_r10 w hC6 hr10
    change (O_set w.toReducedWitness).card = w.n' - w.r₀ at hO_card
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr10, by omega, by omega⟩))))
  · have hle2 := e2_O_le_two_r11 w hC6 hr11
    change (O_set w.toReducedWitness).card = w.n' - w.r₀ at hO_card
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr11, by omega, by omega⟩)))))
  · have hle1 := e2_O_le_one_r12 w hC6 hr12
    change (O_set w.toReducedWitness).card = w.n' - w.r₀ at hO_card
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hr12, by omega, by omega⟩)))))

end

end D6