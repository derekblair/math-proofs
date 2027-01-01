import MathProofs.DyadicRank.StoredBitDelivery
import MathProofs.DyadicRank.StoredBitLevels
import MathProofs.DyadicRank.StoredBitSort

/-! Instantiate the grouped charge with the column-loop account and
the two-buffer moves of the supplied batches. The size hypotheses are
local to a pair of depths and contain no running-time premise. -/
namespace DyadicRank.StoredBit
open Batch (bits bits_mono)

def sortCharge (xs : List (ℕ × ℕ)) :=
  (xs.map fun x => moves (bits x.2) 1 x.2).sum

theorem sortCharge_le (xs : List (ℕ × ℕ)) {e : ℕ} (hm : (xs.map Prod.snd).sum ≤ e) :
    sortCharge xs ≤ 2 * (xs.map Prod.snd).sum * bits e := by
  induction xs with
  | nil => simp [sortCharge]
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons] at hm
    have hx := (moves_clog x.2).trans (Nat.mul_le_mul_left _ (bits_mono
      (show x.2 ≤ e by omega)))
    have ht := ih (by omega)
    unfold sortCharge at ht ⊢
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact (Nat.add_le_add hx ht).trans_eq (by ring)

abbrev Groups := ℕ → ℕ → List (ℕ × ℕ)

namespace Shape

def boundedGroups (s : Shape) (r : ℕ) (f : Groups) :=
  ∀ i < s.height, ∀ j < s.height,
    (∀ x ∈ f i j, x.1 ≤ 2 * r) ∧ (f i j).length ≤ s.n ∧
    ((f i j).map Prod.snd).sum ≤ s.e ∧ ((f i j).map Prod.fst).sum ≤ s.n

def grouped (s : Shape) (f : Groups) :=
  ((List.range s.height).map fun i => ((List.range s.height).map fun j =>
    levelSteps f i j + sortCharge (f i j)).sum).sum

theorem grouped_le (s : Shape) {r Q : ℕ} (hn : s.n + 1 ≤ Q) (he : s.e ≤ Q)
    (hr : r * s.e ≤ Q) (hs : r ^ 2 * s.n ≤ Q) {f : Groups} (hf : s.boundedGroups r f) :
    s.grouped f ≤ 9 * Q * s.logSize ^ 3 := by
  have hL := s.log_min
  have h₁ : s.n + 2 * r * s.e + (2 * r) ^ 2 * s.n ≤ 7 * Q := by
    rw [Nat.mul_pow, Nat.mul_assoc 2 r, Nat.mul_assoc (2 ^ 2)]
    omega
  have h₂ : ∀ i < s.height, ∀ j < s.height,
      levelSteps f i j + sortCharge (f i j) ≤ 9 * Q * s.logSize := by
    intro i hi j hj
    obtain ⟨ha, hk, hm, ht⟩ := hf i hi j hj
    have hc := (batches_le r s.n s.e (f i j) ha hk hm ht).trans h₁
    have hm' := (sortCharge_le _ hm).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hm.trans he)) s.data_le.2.2.1)
    have hq := Nat.le_mul_of_pos_right (7 * Q) (show 0 < s.logSize by omega)
    exact (Nat.add_le_add (hc.trans hq) hm').trans_eq (by ring)
  have hH := s.data_le.2.2.2
  exact (grid_le _ _ _ _ h₂).trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul hH hH)).trans_eq
    (by ring))

theorem grouped_bits (s : Shape) (jobs : (q : ℕ) → Job q)
    (f : ℕ → List ℕ → Groups) {Q r : ℕ} (hp : 1 ≤ s.p)
    (hn : s.n + 1 ≤ Q) (he : s.e ≤ Q) (hr : r * s.e ≤ Q) (hs : r ^ 2 * s.n ≤ Q)
    (hc : ∀ q ∈ s.screened, (jobs q).endPos ≤ words s.n s.e + s.ledger Q)
    (hf : ∀ q ∈ s.screened, ∀ w : List ℕ, w.length = s.p → restricted w →
      s.boundedGroups r (f q w)) :
    s.budget (fun q => (jobs q).charge) (fun q w => s.grouped (f q w)) * s.tariff ≤
      (factor s.p (1 + 4 * ledgerFactor s.p) 9 * (600 * (16 * heapFactor s.p) ^ 7)) *
        Q * s.logSize ^ (s.p + 10) := by
  refine s.linked_bits jobs _ hp hn he hc ?_
  intro q hq w hw hu
  have hL := s.log_min
  exact (s.grouped_le hn he hr hs (hf q hq w hw hu)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))

end Shape
end DyadicRank.StoredBit
