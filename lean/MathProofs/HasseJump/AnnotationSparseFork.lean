import MathProofs.HasseJump.AnnotationSparseSize

/-! # Inputs to the union transition and prefix length

These are bounds on combinatorial quantities in the implementation.
They do not charge equality tests, grouping, arithmetic or tape access.
-/

namespace HasseJump.Clique.Verifier.Sparse

variable {V K : Type} [DecidableEq K] [Fintype K] {ks : List K}

theorem panel_bound (ks : List K) (p : List Bool) :
    ((panel ks).query p).card ≤ 2 ^ (Fintype.card K * Fintype.card K) := by
  unfold panel
  apply (Ledger.card_literal _ _ _ p).trans_eq
  simp only [Panel,Fintype.card_fun,Fintype.card_bool,← pow_mul]

theorem panels_bound (ks : List K) (p : List Bool) :
    (((panel ks).prod (panel ks)).query p).card ≤ 2 ^ (2 * (Fintype.card K * Fintype.card K)) := by
  refine (Ledger.card_prod _ _ _).trans ((Nat.mul_le_mul (panel_bound ks _) (panel_bound ks _)).trans_eq ?_)
  rw [two_mul,pow_add]

variable [DecidableEq V]

/-- The input to the final map at a fork, including both directions of
requests. The lengths of the palette list and of the prefix are unrestricted. -/
theorem fork_bound (all : ∀ i, i ∈ ks) {l r : Term V K} (hl : l.Valid) (hr : r.Valid)
    (p : List Bool) :
    ((((table ks l).prod (table ks r)).prod ((panel ks).prod (panel ks))).query p).card ≤
      (reportSize (Fintype.card K) * (l.verts.card + 1) *
        (reportSize (Fintype.card K) * (r.verts.card + 1))) *
        2 ^ (2 * (Fintype.card K * Fintype.card K)) := by
  apply (Ledger.card_prod _ _ _).trans
  apply Nat.mul_le_mul _ (panels_bound ks _)
  exact (Ledger.card_prod _ _ _).trans (Nat.mul_le_mul (keys_bound all hl _) (keys_bound all hr _))

theorem width_bound [Fintype V] (all : ∀ i, i ∈ ks) (t : Term V K) :
    (table ks t).width ≤ t.nodes * (2 * ks.length * ks.length + 2) := by
  rw [(table_matches all t).width,Counter.width_eq]
  exact questions_length _ _

end HasseJump.Clique.Verifier.Sparse
