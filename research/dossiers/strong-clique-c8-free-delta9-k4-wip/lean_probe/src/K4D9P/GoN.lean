module

public import K4D9P.Q6

/-! K4D9P.GoN — `go6_sound` for any bit width N (the enumeration `go6` itself is width-free); used for the 13-bit 5 + 3
masks of the Δ = 9 (4,3) link (phase B1; copy of `K4D9P.go6_sound` with 15 ↦ N; native, Neon review pending). -/

@[expose] public section
namespace K4D9P
open K4D9C

theorem goN_sound (N E : Nat) (L : List Nat) : ∀ n k inc, k + n = N → inc < 2 ^ k → go6 E L n k inc = true →
    ∀ qm, qm < 2 ^ N → (∀ p < k, mem qm p = mem inc p) → popc N qm = E → qm ∈ L := by
  intro n
  induction n with
  | zero =>
    intro k inc hk hinc h qm hqm hmat hE
    simp only [go6] at h
    have hk' : N = k := by omega
    subst hk'
    have : qm = inc := by
      apply Nat.eq_of_testBit_eq
      intro p
      rcases Nat.lt_or_ge p N with hp | hp
      · have := hmat p hp
        rwa [mem_iff_testBit, mem_iff_testBit] at this
      · have h1 := mem_ge hqm hp
        have h2 := mem_ge hinc hp
        rw [mem_iff_testBit] at h1 h2
        rw [h1, h2]
    subst this
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact absurd hE h
    · simpa using h
  | succ n ih =>
    intro k inc hk hinc h qm hqm hmat hE
    simp only [go6, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h0, h1⟩
    · exfalso
      rw [popc_cntR] at h hE
      have hc : cntR (fun p => mem qm p) k = cntR (fun p => mem inc p) k := cntR_congr _ _ k hmat
      have h1 := cntR_split (fun p => mem qm p) k N (by omega)
      have h2 := cntR_tail (fun p => mem qm p) k N
      have h3 := cntR_mono_n (fun p => mem qm p) k (N - k)
      rw [show k + (N - k) = N by omega] at h3
      omega
    · cases hb : mem qm k
      · refine ih (k + 1) inc (by omega) (Nat.lt_of_lt_of_le hinc (Nat.pow_le_pow_right (by omega) (by omega))) h0
          qm hqm ?_ hE
        intro p hp
        rcases Nat.lt_or_ge p k with h | h
        · exact hmat p h
        · have : p = k := by omega
          subst this; rw [hb, mem_ge hinc (Nat.le_refl _)]
      · refine ih (k + 1) (inc ||| 2 ^ k) (by omega) (Nat.or_lt_two_pow (Nat.lt_of_lt_of_le hinc
          (Nat.pow_le_pow_right (by omega) (by omega))) (Nat.pow_lt_pow_right (by omega) (by omega))) h1 qm hqm ?_ hE
        intro p hp
        rw [mem_or, mem_two_pow]
        rcases Nat.lt_or_ge p k with h | h
        · rw [hmat p h]; simp [Nat.ne_of_lt h]
        · have : p = k := by omega
          subst this; simp [hb]

end K4D9P
end
