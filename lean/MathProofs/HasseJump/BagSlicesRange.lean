import MathProofs.HasseJump.BagSlicesAdaptive

/-! # Separating the width exponent from the vertex polynomial

Above twice the polynomial degree we can cancel the vertex factor
after squaring. This gives a polynomial in the width for the number
of vertices. The converse bounds the padding for the entire search.
-/

namespace HasseJump.Frontier.Exact.Slices
open HasseTreedepth Param Transfer.Traversal

def region (K d : ℕ) (P : Poset) :=
  let w := treewidth (HasseAdj P.code.rel)
  w ≤ K ∨ P.code.N+1 ≤ (w+2)^d

def Covered (A : Poset → Prop) := ∃ K d, ∀ P, A P → region K d P

theorem region_exact {K d : ℕ} {P : Poset} (h : region K d P) :
    (adaptive K d P).2.2.1 = treewidth (HasseAdj P.code.rel) := by
  refine (adaptive_exact K d P ?_).1
  rcases h with h | h
  · exact .inl h
  · exact .inr (h.trans (Nat.pow_le_pow_left (by omega) _))

private theorem square {x w b c e : ℕ} (hb : 2 ≤ b) (hx : 0 < x)
    (large : 2*e ≤ w+1) (h : x^(w+1) ≤ c * (b+x)^e) :
    x^(w+1) ≤ b^((c*2^e + e)*2) := by
  have le : x^(w+1) ≤ (c*2^e * b^e) * x^e := by
    have sum : b+x ≤ 2*b*x := by nlinarith
    refine h.trans ((Nat.mul_le_mul_left c (Nat.pow_le_pow_left sum e)).trans_eq ?_)
    rw [mul_pow,mul_pow]
    ring
  have small : (x^e)^2 ≤ x^(w+1) := by
    rw [← pow_mul,Nat.mul_comm e 2]
    exact Nat.pow_le_pow_right hx large
  have sq := Nat.pow_le_pow_left le 2
  rw [mul_pow] at sq
  have cut : x^(w+1) ≤ (c*2^e * b^e)^2 := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos hx : 0 < x^(w+1))
    rw [← pow_two (x^(w+1)),Nat.mul_comm (x^(w+1)) ((c*2^e * b^e)^2)]
    exact sq.trans (Nat.mul_le_mul_left _ small)
  have cost : c*2^e ≤ b^(c*2^e) :=
    (show c*2^e < 2^(c*2^e) from Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hb _)
  rw [pow_mul b (c*2^e + e) 2,pow_add b (c*2^e) e]
  exact cut.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ cost) 2)

theorem lower_region {P : Poset} {c e : ℕ}
    (bound : 2 ≤ P.code.N → (P.code.N+1)^(treewidth (HasseAdj P.code.rel)+1) ≤
      c * (Power.base P + P.code.N + 1)^e) :
    region (2*e) ((c*2^e + e)*2 + 1) P := by
  let w := treewidth (HasseAdj P.code.rel)
  let d := (c*2^e + e)*2
  change w ≤ 2*e ∨ P.code.N+1 ≤ (w+2)^(d+1)
  by_cases wide : w ≤ 2*e
  · exact .inl wide
  right
  by_cases hn : 2 ≤ P.code.N
  · have le := bound hn
    rw [Nat.add_assoc (Power.base P)] at le
    have h := square (w := w) (Power.base_ge P) (Nat.succ_pos P.code.N) (by omega) le
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < w+2) (Nat.le_succ d))
    apply (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero w)).mp
    rw [← pow_mul,Nat.mul_comm d,pow_mul (w+2) (w+1) d]
    exact h
  · calc
      P.code.N+1 ≤ (w+2)^1 := by rw [pow_one]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem upper_region {P : Poset} {K d : ℕ} (h : region K d P) :
    (P.code.N+1)^(5*(treewidth (HasseAdj P.code.rel)+1)+1) ≤
      (P.code.N+1)^(5*(K+1)+1) + Power.base P ^ (6*d) := by
  let w := treewidth (HasseAdj P.code.rel)
  change w ≤ K ∨ P.code.N+1 ≤ (w+2)^d at h
  rcases h with h | h
  · exact le_trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_le_succ
      (Nat.mul_le_mul_left 5 (Nat.succ_le_succ h)))) (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine (Nat.pow_le_pow_left h _).trans ?_
  change ((w+2)^d)^(5*(w+1)+1) ≤ ((w+2)^(w+1))^(6*d)
  rw [← pow_mul,← pow_mul,Nat.mul_comm d,← Nat.mul_assoc]
  exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))

end HasseJump.Frontier.Exact.Slices
