import MathProofs.HasseStarForest.IntervalCRT
import MathProofs.HasseStarForest.ScanLift
import MathProofs.HasseStarForest.CliqueNetworkQuerySize

namespace HasseStarForest.IntervalGrouping
open IntervalStarOracleSize IntervalStarHasse OracleResidue PartiteClique ChineseRemainder PrimeSearch
open scoped Classical
noncomputable section

theorem bounded_recovery (B N c : ℕ) (hc : c ≤ N.factorial)
    (r : Fin (N+1) → ℕ)
    (hr : ∀ i, c % selected (B+N+1) (N+1) i = r i % selected (B+N+1) (N+1) i) :
    c = PrimeSearch.lift (B+N+1) (N+1) r := by
  rw [lift_eq]
  have lo := (selected_spec (B+N+1) (N+1)).2.2.1
  apply eq_crtLift
  · apply lt_of_le_of_lt hc
    apply lt_of_le_of_lt (Nat.factorial_le_pow N)
    have h : N ^ N < (N+2) ^ (N+1) := by
      rw [pow_succ]
      exact lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : N ≤ N+2) N)
        (by nlinarith [show 0 < (N+2)^N by positivity])
    apply h.trans_le
    rw [← show (∏ _ : Fin (N+1), (N+2)) = (N+2)^(N+1) by simp]
    exact Finset.prod_le_prod fun i _ => by have := lo i; omega
  · exact hr

variable {K : ℕ} {E : Type} [Fintype E] (src : E → Fin K)
  (dst : E → Option (Fin K)) (d : E → ℕ) (P : Fin K → Type)
  [∀ i, Fintype (P i)] [Fintype (Node K E (starLeaves d) P)]

local notation "L" => Node K E (starLeaves d) P
local notation "R" => oracleLe src dst (starLeaves d) P
local notation "D" => (fun i => Fintype.card (P i))
local notation "B" => (K + ((∑ t, Fintype.card (P t)) + ∑ e, d e))
local notation "N" => (Fintype.card L)

local notation "b₀" => (B+N+1)
local notation "q" => (selected b₀ (N+1))

theorem recover_scan (hd : ∀ e, 0 < d e) (hfwd : Cut.Forward src dst) :
    Nat.card (LinearExtensions L R) = PrimeSearch.lift b₀ (N+1)
      (fun i => letI : Fact (q i).Prime := ⟨(selected_spec b₀ (N+1)).1 i⟩
                decodeGraph src dst d P (q i)) := by
  apply bounded_recovery _ _ _ (extension_bound L R)
  let p := q
  have hp := (selected_spec b₀ (N+1)).1
  have lo := (selected_spec b₀ (N+1)).2.2.1
  have big (i) : B < p i := Nat.lt_trans (by omega : B < b₀) (lo i)
  · intro i
    let hpFact : Fact (p i).Prime := ⟨hp i⟩
    have h := congrArg ZMod.val (count_residue src dst d P hd hfwd (big i))
    rw [ZMod.val_natCast, ← graph_residue src dst d D (n := B) le_rfl] at h
    change _ = decodeGraph src dst d P (p i) % p i
    rw [← show Nat.card (LinearExtensions L R) % p i = decodeGraph src dst d P (p i) from h,
      Nat.mod_mod]

end
end HasseStarForest.IntervalGrouping

namespace HasseStarForest.CliqueNetwork
open PartiteClique PrimeSearch OracleResidue

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k)

local notation "G" => (ofSimpleGraph H k)
local notation "net" => (mkNetwork G hk)
local notation "b₀" => (primeBound net)
local notation "q" => (selected b₀ k)

theorem clique_scan :
    k.factorial * kcliqueCount H k = PrimeSearch.lift b₀ k
      (fun i => @decoder k G net (q i) ⟨(selected_spec b₀ k).1 i⟩
        (extensionCount (net).src (net).dst (net).d (net).T (q i))) := by
  rw [lift_eq, mcliqueCount_eq_crtLift_of_decoder net (by omega) (mkNetwork_U_pos G hk)
    q _ _ (selected_spec b₀ k).2.2.1]
  exact (mcliqueCount_ofSimpleGraph H k).symm

theorem scan_bounds :
    let M := bound ((scale k (Fintype.card V))^56) k
    (search b₀ k).2 ≤ (M+1)^2 ∧
    ∀ i, oracleSize net (q i) < (k^2 + 2) * M := by
  have hb : b₀ ≤ (scale k (Fintype.card V))^56 := primeBound_mkNetwork_le G hk
  have hm : bound b₀ k ≤ bound ((scale k (Fintype.card V))^56) k := by
    unfold bound
    gcongr
  refine ⟨(search_spec b₀ k).2.2.2.trans ?_, fun i => ?_⟩
  · gcongr
  · have h := oracleSize_lt net (mkNetwork_U_pos G hk)
      (lt_of_primeBound_lt net ((selected_spec b₀ k).2.2.1 i)).2.1
    rw [anchorCount_mkNetwork G hk] at h
    exact h.trans_le (Nat.mul_le_mul_left _ (((selected_spec b₀ k).2.2.2 i).trans hm))

end HasseStarForest.CliqueNetwork
