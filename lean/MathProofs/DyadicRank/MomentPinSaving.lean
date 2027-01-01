import MathProofs.DyadicRank.MomentPinBudget

/-! On acceptance compare the two charge bounds directly. Filtering
is worthwhile for this comparison only if it repays the extra pass. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Finset Route Sieve
open Sieve.Pinned (Rows)
variable {n p M : ℕ}

theorem pin_saving (n A α e r M p : ℕ) {s v : ℕ} (hs : 0 < s) (hv : s ≤ v) :
    let q := Radix.requests (WordSieve.bound n M p)
    pinsFast n A α e r M p s + (v-s)*pinPrice n α r M p q = pinsFast n A α e r M p v := by
  intro q
  rw [pinsFast_split n A α e r M p hs,pinsFast_split n A α e r M p (hs.trans_le hv)]
  change pinSetup n A α e r M p q + s*pinPrice n α r M p q + (v-s)*pinPrice n α r M p q =
    pinSetup n A α e r M p q + v*pinPrice n α r M p q
  rw [Nat.add_assoc,← Nat.add_mul,Nat.add_sub_of_le hv]

set_option maxHeartbeats 800000 in
theorem sparseBudget_saving (A α r : ℕ) (N : Input n) {w : Rows n p}
    (hw : ∀ j, small M (w j)) (hg : pinGate (pinDegrees N) M w = true) :
    let s := (sparsePins (pinDegrees N) M w).card
    let v := (profileKeys M w).card
    let e := Arena.entries N
    let q := Radix.requests (WordSieve.bound n M p)
    sparseBudget A α r M N w + (v-s)*pinPrice n α r M p q =
      compactFast A α e r M w + surveyLimit n e + siteFee n p := by
  have h := ((pinGate_iff _ hw).mp hg).1
  have hv : sparsePins (pinDegrees N) M w ⊆ profileKeys M w := filter_subset _ _
  have he := pin_saving n A α (Arena.entries N) r M p (sparsePins_pos hw hg) (card_le_card hv)
  simp only [sparseBudget,compactFast,frontLimit,sparseFront,ite_eq_left hg,ite_eq_left h]
  rw [Nat.add_assoc,he]
  ring

end DyadicRank.Cache.Slots.Deferred.Direct
