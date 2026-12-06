module

public import K4D9R.DenseDef
import K4D9R.DenseC5
import K4D9R.DenseC6.M0
import K4D9R.DenseC6.M1
import K4D9R.DenseC6.M2
import K4D9R.DenseC6.M3

/-!
K4D9R.Dense — B3 item 1(b,c) (DESIGN_REST_NEON §5.3; native, Neon review pending). For a symmetric irreflexive Bool
relation `r` on `Fin 5` / `Fin 6` with `cntL n r = 2e`: 5v e ≥ 7 ⇒ K3, 5v e ≥ 9 ⇒ K5 − e, 6v e ≥ 10 ⇒ K3 (Mantel),
6v e ≥ 13 ⇒ K5 − e. Exhaustive mask checks from K4D9R.DenseC5 / DenseC6.M0..3 (private imports).
-/

@[expose] public section
namespace K4D9R.Dense

theorem all5 : ∀ m < 2 ^ 10, Q2 5 14 18 m = true :=
  cover _ 8 128 fun i hi => d5g0 i (Nat.zero_le _) hi

theorem all6 : ∀ m < 2 ^ 15, Q2 6 20 26 m = true := by
  have := cover (Q2 6 20 26) 256 128 fun i hi => by
    rcases Nat.lt_or_ge i 64 with h0 | h0
    · exact d6g0 i (Nat.zero_le _) h0
    rcases Nat.lt_or_ge i 128 with h1 | h1
    · exact d6g64 i h0 h1
    rcases Nat.lt_or_ge i 192 with h2 | h2
    · exact d6g128 i h1 h2
    · exact d6g192 i h2 hi
  exact this

theorem tri5 (r : Fin 5 → Fin 5 → Bool) (hs : ∀ i j, r i j = r j i) (hi : ∀ i, r i i = false) (h : 14 ≤ cntL 5 r) :
    ∃ i j k, r i j = true ∧ r i k = true ∧ r j k = true :=
  triB_spec ((of_all all5 r (rgL5 r hs hi) (Lr_len5 r)).1 h)

theorem k5m5 (r : Fin 5 → Fin 5 → Bool) (hs : ∀ i j, r i j = r j i) (hi : ∀ i, r i i = false) (h : 18 ≤ cntL 5 r) :
    ∃ a0 a1 a2 a3 a4, r a0 a1 = true ∧ r a0 a2 = true ∧ r a0 a3 = true ∧ r a0 a4 = true ∧ r a1 a2 = true ∧
      r a1 a3 = true ∧ r a1 a4 = true ∧ r a2 a3 = true ∧ r a2 a4 = true ∧ a3 ≠ a4 :=
  k5mB_spec ((of_all all5 r (rgL5 r hs hi) (Lr_len5 r)).2 h)

theorem tri6 (r : Fin 6 → Fin 6 → Bool) (hs : ∀ i j, r i j = r j i) (hi : ∀ i, r i i = false) (h : 20 ≤ cntL 6 r) :
    ∃ i j k, r i j = true ∧ r i k = true ∧ r j k = true :=
  triB_spec ((of_all all6 r (rgL6 r hs hi) (Lr_len6 r)).1 h)

theorem k5m6 (r : Fin 6 → Fin 6 → Bool) (hs : ∀ i j, r i j = r j i) (hi : ∀ i, r i i = false) (h : 26 ≤ cntL 6 r) :
    ∃ a0 a1 a2 a3 a4, r a0 a1 = true ∧ r a0 a2 = true ∧ r a0 a3 = true ∧ r a0 a4 = true ∧ r a1 a2 = true ∧
      r a1 a3 = true ∧ r a1 a4 = true ∧ r a2 a3 = true ∧ r a2 a4 = true ∧ a3 ≠ a4 :=
  k5mB_spec ((of_all all6 r (rgL6 r hs hi) (Lr_len6 r)).2 h)

end K4D9R.Dense
end
