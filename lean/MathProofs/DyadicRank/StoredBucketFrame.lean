import MathProofs.DyadicRank.StoredBucketRun

/-! The dirty suffix may hold other data, even if it starts in the
middle of a byte. Bound the write window by the final node count. -/
noncomputable section
namespace DyadicRank.StoredWalk.Bucket
open Sieve.Pinned.Discovery.Bitmap
open Slab (Bank Window)
open StoredBit.Stream (get set)
variable {n t i x w k j d : ℕ} {u b : Bank} {s : Port}

theorem word_window (x : ℕ) (hi : i < k) (hb : k*w ≤ b.size) :
    Window 0 (k*w) b (set w b i x) := by
  have h : i*w+w ≤ k*w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  exact (Slab.store_spec (Arena.narrow w x) (h.trans hb)).1.widen (Nat.zero_le _) h

theorem clear_window (hn : n ≤ k) (hb : k*w ≤ b.size) :
    Window 0 (k*w) b (clear w n b).heap := by
  induction n generalizing b with
  | zero => exact Window.refl ..
  | succ n ih =>
    have h := word_window 0 hn hb
    exact h.trans (ih (by omega) (hb.trans_eq h.size.symm))

theorem insert_window (y : ℕ) (hx : x < n) (ht : t+1 ≤ k) (hb : base n k*w ≤ b.size) :
    Window 0 (base n k*w) b (insert n w b t x y) := by
  have a := word_window (i := base n t) y (by unfold base; omega) hb
  have c := word_window (i := base n t+1) (get w b x)
    (by unfold base; omega) (hb.trans_eq a.size.symm)
  exact (a.trans c).trans (word_window (t+1) (by unfold base; omega)
    (hb.trans_eq (c.size.trans a.size).symm))

theorem growth (n w d : ℕ) (u : Bank) (k j : ℕ) (s : Port) :
    s.used ≤ (scan n w d u k j s).used := by
  induction k generalizing s j with
  | zero => exact le_rfl
  | succ k ih =>
    rw [scan]
    dsimp only
    refine le_trans ?_ (ih _ _)
    split <;> dsimp only <;> omega

theorem scan_window {e : ℕ} (h : (scan n w d u k j s).used ≤ e)
    (hb : base n e*w ≤ s.heap.size) :
    Window 0 (base n e*w) s.heap (scan n w d u k j s).heap := by
  induction k generalizing s j with
  | zero => exact Window.refl ..
  | succ k ih =>
    rw [scan] at h ⊢
    dsimp only at h ⊢
    by_cases hx : (Slab.fetch d j u).1.val < n
    · rw [ite_eq_left hx] at h ⊢
      have ht := (growth ..).trans h
      have a := insert_window (t := s.used) (Slab.fetch d (j+d) u).1.val hx ht hb
      exact a.trans (ih h (hb.trans_eq a.size.symm))
    · rw [ite_eq_right hx] at h ⊢
      exact ih h hb

theorem frame {p M : ℕ} {N : Graph n} {z : StoredBit.Pattern.Weight p n}
    (h : File.Valid M u N z) (hb : span (File.shape p n M u) ≤ b.size) :
    Window 0 (span (File.shape p n M u)) b (ingest p n M u b).heap := by
  have ht := (ingest_spec h hb).2.1.trans h.edge_count
  have a := clear_window (show n ≤ base n (File.shape p n M u).e by unfold base; omega)
    (show base n (File.shape p n M u).e * width (File.shape p n M u) ≤ b.size from hb)
  unfold ingest at ht ⊢
  exact a.trans (scan_window ht.le (hb.trans_eq a.size.symm))

end DyadicRank.StoredWalk.Bucket
