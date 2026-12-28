import MathProofs.DyadicRank.MomentTwinAuto

/-! The extremal walk input of Section 242 needs only one rectangle
at positive order. Its weights may distinguish every vertex. -/
noncomputable section
namespace DyadicRank.MomentTwin
open Batch (bits)
open Cache (readInts)
open Finset
open MomentTail (window complete complete_counts complete_loopless)
open Sieve Sieve.Pinned
variable {n p M r : ℕ}

def closed (n : ℕ) := augment (complete n) (fun _ => true)

theorem mem_closed (x y : Fin n) : y ∈ closed n x := by
  by_cases h : y = x <;> simp [closed,augment,complete,h]

theorem complete_volume (hn : 0 < n) : (canonical (closed n)).volume ≤ n+1 := by
  let a : Fin n := ⟨0,hn⟩
  let C : Maps n := ⟨fun _ => a,fun _ => a⟩
  have hv : C.Valid (closed n) := by
    constructor
    · intro x
      ext y
      simp only [List.mem_toFinset,mem_closed]
    · intro y
      ext x
      simp only [sources,mem_filter,mem_closed]
  have he : (univ.image (fun _ : Fin n => a)).card ≤ 1 := by
    have hs : univ.image (fun _ : Fin n => a) ⊆ {a} := by
      intro x hx
      obtain ⟨_,_,rfl⟩ := mem_image.mp hx
      exact mem_singleton_self _
    exact (card_le_card hs).trans_eq (card_singleton a)
  have hb : C.volume ≤ (1*1)*(n+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul he he)
  exact (canonical_min hv).trans (hb.trans_eq (by rw [Nat.one_mul,Nat.one_mul]))

theorem complete_window (M : ℕ) (w : Rows n p) (hr : 1 ≤ r) :
    units (complete n) (fun _ => true) M w ≤ window n (Arena.entries (complete n)) r p := by
  by_cases hn : n ≤ 1
  · have hz := (complete_counts n).2
    rw [Nat.sub_eq_zero_of_le hn] at hz
    simp only [zero_pow (by decide : 2 ≠ 0),Nat.mul_zero] at hz
    exact (min_le_right _ _).trans ((MomentPrune.walks_le _ _).trans (hz.trans_le (Nat.zero_le _)))
  · have ha : n ≤ Arena.entries (complete n) := by
      rw [(complete_counts n).1]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have hb := Nat.le_mul_of_pos_right (2*Arena.entries (complete n)) hr
    have ht : n+1 ≤ window n (Arena.entries (complete n)) r p := by
      unfold window
      omega
    exact (min_le_left _ _).trans ((complete_volume (by omega : 0 < n)).trans ht)

set_option maxHeartbeats 800000 in
theorem write_complete (o : Order (Fin n)) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 3 ≤ p) (hr : 1 ≤ r)
    (old : InitialBank (WordSieve.bound n M p)) :
    let y := autoWrite (complete n) (fun _ => true) M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry (complete n) w) ∧
      y.1.size = (2+p)*n ∧
      y.2 ≤ autoPrice n (n*(n-1)) (bits n) (bits M) r p := by
  have h := auto_rank (complete n) (fun _ => true) o complete_loopless w hm hw
    (by omega : 0 < p) old (complete_window M w hr)
  rw [(complete_counts n).1] at h
  exact h

end DyadicRank.MomentTwin
