import MathProofs.HasseJump.ThinExpression
import MathProofs.HasseJump.SixCycleExponent

/-! # Size and exponent accounting for one supplied-expression query

This is arithmetic on a caller's time bounds. In particular the bound
on the overhead is an input, not a cost proof for the compiler.
-/

namespace HasseJump.Thin
open SixCycle HasseTreedepth.Param

variable {q m : ℕ} (I : Input q m)

theorem vertex_bound : Fintype.card (Vertex (graph I)) + 1 ≤ 7 * (q+m+1)^4 := by
  let s := q+m+1
  have n : Fintype.card (Point q m) ≤ s^2 := by
    rw [card_point]
    unfold s
    nlinarith
  have arcs : (graph I).arcs.card ≤ s^4 := by
    have h := Finset.card_le_univ (graph I).arcs
    rw [Fintype.card_prod] at h
    exact h.trans ((Nat.mul_le_mul n n).trans_eq (by ring))
  have le : s^2 ≤ s^4 := succ_pow_le (by decide : 2 ≤ 4)
  have pos : 1 ≤ s^4 := Nat.one_le_pow _ _ (by unfold s; omega)
  rw [order_size]
  change 2 * Fintype.card (Point q m) + 4 * (graph I).arcs.card + 1 ≤ 7 * s^4
  omega

theorem query_bound (t : Clique.Term (Vertex (graph I)) (Palette q))
    (len : t.nodes ≤ (Fintype.card (Vertex (graph I))+1)^2) :
    Fintype.card (Vertex (graph I)) + t.nodes + 1 ≤ 98 * (q+m+1)^8 := by
  have h := Nat.pow_le_pow_left (vertex_bound I) 2
  have le : Fintype.card (Vertex (graph I)) + 1 ≤
      (Fintype.card (Vertex (graph I)) + 1)^2 := by nlinarith
  calc
    _ ≤ 2 * (Fintype.card (Vertex (graph I)) + 1)^2 := by omega
    _ ≤ 2 * (7 * (q+m+1)^4)^2 := Nat.mul_le_mul_left 2 h
    _ = _ := by ring

theorem factor_bound (f : ℕ → ℕ) {k q : ℕ} (h : k ≤ 8*q+7) :
    f k ≤ peak (peak (peak f)) q :=
  (le_peak f (w := 4*q+3) (by omega : k ≤ 2*(4*q+3)+1)).trans
    ((le_peak (peak f) (w := 2*q+1) (by omega : 4*q+3 ≤ 2*(2*q+1)+1)).trans
      (le_peak (peak (peak f)) (w := q) (le_refl _)))

/-- A fixed polynomial overhead and a call of cost f(k)(N+L+1)^e
still give a small factor in q. No monotonicity of f is assumed. -/
theorem one_call {f : ℕ → ℕ} (hf : SmallFactor f) (C a e : ℕ) :
    ∃ g, SmallFactor g ∧ ∀ {q m : ℕ} (I : Input q m)
      (t : Clique.Term (Vertex (graph I)) (Palette q)),
      t.nodes ≤ (Fintype.card (Vertex (graph I))+1)^2 →
      ∀ k ≤ 8*q+7, C * (q+m+1)^a + f k * (Fintype.card (Vertex (graph I))+t.nodes+1)^e ≤
        g q * (q+m+1)^(a+8*e) := by
  refine ⟨_,hf.peak.peak.peak.affine C (98^e),?_⟩
  intro q m I t len k hk
  have call : f k * (Fintype.card (Vertex (graph I))+t.nodes+1)^e ≤
      98^e * peak (peak (peak f)) q * (q+m+1)^(8*e) := by
    refine (Nat.mul_le_mul (factor_bound f hk) (Nat.pow_le_pow_left (query_bound I t len) e)).trans ?_
    rw [mul_pow,← pow_mul]
    exact le_of_eq (by ring)
  rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (succ_pow_le (Nat.le_add_right a (8*e))))
    (call.trans (Nat.mul_le_mul_left _ (succ_pow_le (Nat.le_add_left (8*e) a))))

end HasseJump.Thin
