import MathProofs.DyadicRank.MomentWireFeed

/-! An arbitrary prefix may be overwritten. Keep both the length and
every suffix starting past the write boundary, including a later one. -/
noncomputable section
namespace DyadicRank.MomentReuse
open MomentWire (Cells)
variable {s t u : Cells} {a b : ℕ}

structure Keeps (a : ℕ) (s t : Cells) : Prop where
  size : t.length = s.length
  tail : ∀ j, a ≤ j → t.drop j = s.drop j

theorem Keeps.refl (a : ℕ) (s : Cells) : Keeps a s s :=
  ⟨rfl,fun _ _ => rfl⟩

theorem Keeps.chain (h : Keeps a s t) (g : Keeps b t u) : Keeps (max a b) s u :=
  ⟨g.size.trans h.size,fun j hj =>
    (g.tail j ((le_max_right _ _).trans hj)).trans (h.tail j ((le_max_left _ _).trans hj))⟩

theorem Keeps.step (h : Keeps a s t) (g : Keeps a t u) : Keeps a s u :=
  ⟨g.size.trans h.size,fun j hj => (g.tail j hj).trans (h.tail j hj)⟩

theorem drop_overwrite (xs s : Cells) (j : ℕ) (h : xs.length ≤ j) :
    (xs ++ s.drop xs.length).drop j = s.drop j := by
  induction xs generalizing s j with
  | nil => simp
  | cons x xs ih =>
    cases j with
    | zero => simp at h
    | succ j =>
      have hl := Nat.le_of_succ_le_succ h
      cases s with
      | nil => simpa using ih [] j hl
      | cons y s => exact ih s j hl

theorem replaced {xs : Cells} (he : xs.length = a) (ht : t = xs ++ s.drop a)
    (hl : t.length = s.length) : Keeps a s t := by
  subst a
  subst t
  exact ⟨hl,drop_overwrite xs s⟩

end DyadicRank.MomentReuse
