import MathProofs.DyadicRank.FlatEdit

/-! The first i destination cells encode the old lengths. All later
cells remain vacant. The new width can be smaller than the old width
as long as the entire live prefix fits. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
variable {m c s d i : ℕ} {a : Pool m c} {q : Pool s d}

structure Retabled (a : Pool m c) (q : Pool s d) (i : ℕ) : Prop where
  total : q.pos s = a.pos i
  old : ∀ j < i, q.len j = a.len j
  free : ∀ j < s, i ≤ j → q.len j = 0

theorem Retabled.start (a : Pool m c) (s d : ℕ) : Retabled a (boot s d).1 0 := by
  obtain ⟨_,hz,hl,_⟩ := boot_spec s d
  exact ⟨hz,fun _ hj => by omega,fun j hj _ => hl j hj⟩

theorem Retabled.offset (e : Retabled a q i) (j : ℕ) (hj : j ≤ i) :
    q.pos j = a.pos j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change q.pos j + q.len j = a.pos j + a.len j
    rw [ih (by omega),e.old j hj]

theorem Retabled.next (e : Retabled a q i) (hf : q.Fits)
    (hi : i < s) (hd : a.pos (i+1) ≤ d) :
    let v := q.replace i (a.len i) q.data
    v.Fits ∧ Retabled a v (i+1) := by
  change a.pos i + a.len i ≤ d at hd
  have hw : a.len i ≤ d := by omega
  have f := replace_spec hf hi hw q.data
  have hz := f.after hi
  rw [e.free i hi le_rfl,add_zero,e.total] at hz
  refine ⟨⟨f.size.trans hf.table,hf.data,hz.trans_le hd⟩,hz,?_,?_⟩
  · intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | h
    · exact f.here
    · exact (f.away j h.ne).trans (e.old j h)
  · intro j hj hu
    exact (f.away j (by omega)).trans (e.free j hj (by omega))

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
