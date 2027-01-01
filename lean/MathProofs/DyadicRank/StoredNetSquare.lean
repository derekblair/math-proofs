import MathProofs.DyadicRank.StoredNetSquarePrice

/-! Compilation, register bounds and dual semantics of a batch of
squares. Every gate in every mixture is included in the price. -/
noncomputable section
namespace DyadicRank.StoredNet
open StoredBuild (Small leaf_small)

theorem square_valid (X : Type) [Fintype X] [Layout X] (q : ℕ) [Fact q.Prime] (b m : ℕ) :
    (square X q b m).Valid (Coeff q) ∧
      (square X q b m).cost ≤ Fintype.card X * squareCharge b m := by
  induction m generalizing X with
  | zero =>
    have h (z : Cell X 0) : Small 5 (scalarMix X z) :=
      Small.times (leaf_small _) (leaf_small _)
    rw [square]
    obtain ⟨ha,hb⟩ := table_spec (Coeff q) (scalarMix X) h
    rw [cell_card,pow_zero (16 : ℕ),Nat.mul_one] at hb
    exact ⟨ha,hb⟩
  | succ m ih =>
    obtain ⟨ha,hu⟩ := table_spec (Coeff q) (preMix X b q m) (preMix_size b q m)
    obtain ⟨hc,hv⟩ := table_spec (Coeff q) (postMix X b q m) (postMix_size b q m)
    obtain ⟨hd,hw⟩ := ih (Branch X)
    rw [square,Net.seq_cost,Net.seq_cost]
    exact ⟨(ha.seq hd).seq hc,(Nat.add_le_add (Nat.add_le_add hu hw) hv).trans
      (squareCharge_step X b m)⟩

theorem square_spec (X : Type) [Fintype X] [Layout X] {q b : ℕ} [Fact q.Prime]
    (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0) (m : ℕ) :
    (square X q b m).Valid (DualNumber (ZMod q)) ∧
      (square X q b m).cost ≤ Fintype.card X * (48^m * (10000*(b+1))) ∧
      ∀ (v : Cell X m ⊕ Cell X m → DualNumber (ZMod q)) (x : X) (i j : Fin (4^m)),
        (square X q b m).eval v (x,i,j) = ∑ k, v (.inl (x,i,k)) * v (.inr (x,k,j)) := by
  obtain ⟨ha,hb⟩ := square_valid X q b m
  exact ⟨ha,hb.trans (Nat.mul_le_mul_left _ (squareCharge_le b m)),square_eval X hq ho m⟩

end DyadicRank.StoredNet
