import MathProofs.DyadicRank.StoredBitIssue

/-! Capacity and live sources suffice for the forward bit trace. The
code lists the newest command first, as in the separate-view model. -/
noncomputable section
namespace DyadicRank.StoredBit.Stream
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {q w : ℕ} {t : Code (ZMod q)} {b : Bank}

theorem info (w : ℕ) (b : Bank) (t : Code (ZMod q)) :
    (fill w b t).next = cursor t ∧ (fill w b t).link = top t ∧
      (fill w b t).count = (records t).length := by
  induction t with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons u t ih =>
    cases u <;> simp [fill, issue, ih.1, ih.2.1, ih.2.2, top, cursor, records]

theorem fill_spec [NeZero q] (hq : q < 2 ^ w) (h : legal t) (hc : cursor t < 2 ^ w)
    (hb : cursor t * w ≤ b.size) :
    (fill w b t).bank.size = b.size ∧ View w (fill w b t).bank (values t) (fun _ => 0) t := by
  induction t with
  | nil => exact ⟨rfl, trivial⟩
  | cons u t ih =>
    have hs := start_le u (cursor t)
    have hp : legal t := by cases u with
                            | leaf => exact h
                            | gate => exact h.1
    rw [cursor] at hc hb
    obtain ⟨he, hv⟩ := ih hp (by omega) ((Nat.mul_le_mul_right _ (by omega)).trans hb)
    let xs := fields u (top t) (values t)
    have hk : (start u (cursor t) + xs.length) * w ≤ (fill w b t).bank.size := by
      rw [fields_length, he]
      exact hb
    obtain ⟨hz, hold, hy⟩ := write_spec xs hk (fields_fit h hq (by omega))
    have hf : (fill w b (u :: t)).bank =
        write w xs (start u (cursor t)) (fill w b t).bank := by
      have heq := fields_eq h hv
      obtain ⟨h₁, h₂, -⟩ := info w b t
      unfold xs
      rw [← heq]
      cases u <;> simp only [fill, issue, h₁, h₂]
    rw [hf]
    exact ⟨hz.trans he, place hy (hv.keep (fun j hj => hold j (hj.trans_le hs.1))
      (fun _ hj => old_value hj u) (fun _ _ => rfl))⟩

end DyadicRank.StoredBit.Stream
