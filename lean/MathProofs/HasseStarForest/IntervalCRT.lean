import MathProofs.HasseStarForest.IntervalGraph
import MathProofs.HasseStarForest.IntervalRecovery
import MathProofs.HasseStarForest.PrimeWindow
import MathProofs.HasseStarForest.ChineseRemainder

namespace HasseStarForest.IntervalGrouping
open IntervalStarOracleSize IntervalStarHasse OracleResidue PartiteClique ChineseRemainder
open scoped Classical
noncomputable section

theorem extension_bound (X : Type) [Fintype X] (r : X → X → Prop) :
    Nat.card (LinearExtensions X r) ≤ (Fintype.card X).factorial := by
  unfold LinearExtensions
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_equiv (Fintype.equivFin X))

variable {K : ℕ} {E : Type} [Fintype E] (src : E → Fin K)
  (dst : E → Option (Fin K)) (d : E → ℕ) (P : Fin K → Type)
  [∀ i, Fintype (P i)] [Fintype (Node K E (starLeaves d) P)]

local notation "L" => Node K E (starLeaves d) P
local notation "R" => oracleLe src dst (starLeaves d) P
local notation "D" => (fun i => Fintype.card (P i))
local notation "B" => (K + ((∑ t, Fintype.card (P t)) + ∑ e, d e))
local notation "N" => (Fintype.card L)

def decodeGraph (p : ℕ) [Fact p.Prime] : ℕ :=
  ((Nat.factorial N : ZMod p) * ((∏ e, (d e : ZMod p))⁻¹ *
    (mcliqueCount (queryGraph src dst d D B p) : ZMod p))).val

theorem recover (hd : ∀ e, 0 < d e) (hfwd : Cut.Forward src dst) :
    ∃ (p : Fin (N+1) → ℕ) (hp : ∀ i, (p i).Prime) (inj : Function.Injective p),
      (∀ i, B < p i) ∧ (∀ i, p i ≤ (8*(B+N+1+(N+1)+1))^2) ∧
      Nat.card (LinearExtensions L R) = crtLift p
        (fun i => letI : Fact (p i).Prime := ⟨hp i⟩
                  decodeGraph src dst d P (p i)) hp inj := by
  obtain ⟨p, hp, inj, lo, hi⟩ := PrimeSearch.window (B+N+1) (N+1)
  have big (i) : B < p i := by have := lo i; omega
  refine ⟨p, hp, inj, big, hi, eq_crtLift _ _ _ _ ?_ ?_⟩
  · apply lt_of_le_of_lt (extension_bound L R)
    apply lt_of_le_of_lt (Nat.factorial_le_pow N)
    have h : N ^ N < (N+2) ^ (N+1) := by
      rw [pow_succ]
      exact lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : N ≤ N+2) N)
        (by nlinarith [show 0 < (N+2)^N by positivity])
    apply h.trans_le
    rw [← show (∏ _ : Fin (N+1), (N+2)) = (N+2)^(N+1) by simp]
    exact Finset.prod_le_prod fun i _ => by have := lo i; omega
  · intro i
    let hpFact : Fact (p i).Prime := ⟨hp i⟩
    have h := congrArg ZMod.val (count_residue src dst d P hd hfwd (big i))
    rw [ZMod.val_natCast, ← graph_residue src dst d D (n := B) le_rfl] at h
    change _ = decodeGraph src dst d P (p i) % p i
    rw [← show Nat.card (LinearExtensions L R) % p i = decodeGraph src dst d P (p i) from h,
      Nat.mod_mod]

end
end HasseStarForest.IntervalGrouping
