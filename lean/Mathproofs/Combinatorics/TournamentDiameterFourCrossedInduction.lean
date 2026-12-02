import Mathproofs.Combinatorics.TournamentDiameterFourPeripheral
import Mathproofs.Combinatorics.TournamentDiameterFourOneSided
import Mathproofs.Combinatorics.TournamentDiameterFourExtremeSmall

/-! Assembly of the fully crossed radius-two induction. -/
namespace Sumner.DiameterFour

open scoped BigOperators
open Sumner.MedianOrders (Tournament)

variable {V : Type*} [DecidableEq V]

theorem actual_extreme_small (A : V → V → Prop) [DecidableRel A] :
    ExtremeSmallCase A := by
  intro T host L H a b X Y u v x y ha _ _ _ xSum ySum size _ Hhost _ _
    hv hu largest _ lowerH highOut strongY xp cap
  exact extreme_small_host_embedding A T host H a b X Y u v x y ha
    xSum ySum size Hhost hv hu largest lowerH highOut strongY xp cap

private theorem sorted_tail {a : ℕ} (y : Fin (a+1) → ℕ)
    (sorted : (List.ofFn y).Pairwise (fun r s : ℕ => s ≤ r)) :
    (List.ofFn (fun i : Fin a => y i.succ)).Pairwise (fun r s : ℕ => s ≤ r) := by
  rw [List.ofFn_succ] at sorted
  exact (List.pairwise_cons.mp sorted).2

/-- The fully crossed radius-two analogue for all nonzero arm counts,
    with both signed leaf lists in decreasing index order. -/
theorem fully_crossed_sorted (A : V → V → Prop) [DecidableRel A]
    (T : Tournament A) (host : Finset V) (a b : ℕ) (x : Fin b → ℕ) (y : Fin a → ℕ)
    (counts : 0 < a+b)
    (xp : ∀ i, 0 < x i) (yp : ∀ i, 0 < y i)
    (xs : (List.ofFn x).Pairwise (fun r s : ℕ => s ≤ r))
    (ys : (List.ofFn y).Pairwise (fun r s : ℕ => s ≤ r))
    (size : host.card = hostOrder (∑ i : Fin b, x i) (∑ i : Fin a, y i) a b) :
    CrossedHostCopy A host x y := by
  have main (k : ℕ) :
      ∀ (B : V → V → Prop) [DecidableRel B], Tournament B →
      ∀ (P : Finset V) (i j : ℕ) (d : Fin j → ℕ) (e : Fin i → ℕ),
      i+j = k → 0 < i+j →
      (∀ z, 0 < d z) → (∀ z, 0 < e z) →
      (List.ofFn d).Pairwise (fun r s : ℕ => s ≤ r) →
      (List.ofFn e).Pairwise (fun r s : ℕ => s ≤ r) →
      P.card = hostOrder (∑ z : Fin j, d z) (∑ z : Fin i, e z) i j →
      CrossedHostCopy B P d e := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro B dB TB P i j d e eqk pos dp ep ds es cardP
      cases i with
      | zero =>
        apply sink_only_host_embedding B TB P j d e (by omega) dp
        simpa using cardP
      | succ i =>
        cases j with
        | zero =>
          apply source_only_host_embedding B TB P (i+1) d e (by omega) ep
          simpa using cardP
        | succ j =>
          let X := ∑ z : Fin (j+1), d z
          let Y := ∑ z : Fin (i+1), e z
          let BB := oppositeArc B
          letI : DecidableRel BB := fun s t => dB t s
          have TBB : Tournament BB := oppositeTournament TB
          have source : ProperSourceAt B P d e := by
            intro S _ hS
            apply ih (i+(j+1)) (by omega) B TB S i (j+1) d (fun z => e z.succ)
              rfl (by omega) dp (fun z => ep z.succ) ds (sorted_tail e es)
            rw [hS]
            simp only [hostOrder,half,arms]
            omega
          have sink : ProperSourceAt BB P e d := by
            intro S _ hS
            apply ih (j+(i+1)) (by omega) BB TBB S j (i+1) e (fun z => d z.succ)
              rfl (by omega) ep (fun z => dp z.succ) es (sorted_tail d ds)
            rw [hS]
            simp only [hostOrder,half,arms]
            omega
          have peripheral :=
            peripheral_of_proper_sources B TB P i j X Y d e rfl rfl source sink
          exact fully_crossed_driver B TB P i j X Y d e rfl rfl dp ep ds es cardP
            peripheral (actual_extreme_small B) (actual_extreme_small BB)
  exact main (a+b) A T host a b x y rfl counts xp yp xs ys size

#print axioms Sumner.DiameterFour.actual_extreme_small
#print axioms Sumner.DiameterFour.fully_crossed_sorted

end Sumner.DiameterFour
