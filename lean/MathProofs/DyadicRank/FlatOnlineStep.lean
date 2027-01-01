import MathProofs.DyadicRank.FlatOnlinePut

/-! The two scans use only the current directory. There is no
lookahead, upper arity, address width or supplied memory. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
variable {m c : ℕ} {a : Pool m c} {b : Bank} {t : Demand}

def edit (v : State) : Op → (Option ℕ × State) × ℕ × ℕ
  | .put w x =>
    let g := findGap 0 v.bits v.data v.slots 0
    let z := tally 0 v.bits v.data v.slots
    let r := write v.slots v.bits (max v.slots (g.1+1))
      (max v.bits (z.1+w)) v.data x
    (r.1,g.2+z.2+r.2.1,r.2.2)
  | .drop i =>
    let r := retire 0 v.slots v.bits v.data i
    ((none,{v with data := r.1.2}),r.2,v.data.size)

def wanted (t : Demand) : Op → Option ℕ
  | .put _ _ => some t.gap
  | .drop _ => none

def charge (m c s d : ℕ) :=
  2*stop 0 m c+(adaptLimit m c s d+editLimit s d)

theorem Present.edit_spec (h : Present b a t) (op : Op) (ho : positive [op]) :
    let r := edit ⟨m,c,b⟩ op
    let u := r.1.2
    r.1.1 = wanted t op ∧ Valid u (t.next op) ∧
      u.slots = max m (need t [op]).1 ∧ u.bits = max c (need t [op]).2 ∧
      r.2.1 ≤ charge m c u.slots u.bits ∧ r.2.2 ≤ 2*stop 0 m c+3*stop 0 u.slots u.bits := by
  cases op with
  | drop i =>
    obtain ⟨_,hp,e⟩ := h.image.retire_eq i
    have hl := hp.trans_le (retire_le h.image.fits i)
    simp only [edit,wanted,need,Nat.max_zero]
    exact ⟨trivial,⟨_,⟨e.image,h.lengths.drop i,(congrArg Nat.succ e.frame.size).trans h.size⟩⟩,
      trivial,trivial,(hl.trans (Nat.le_add_left _ _)).trans (Nat.le_add_left _ _),
      h.bound.trans (Nat.le_add_right _ _)⟩
  | put w x =>
    have he := h.write_spec (le_max_left m (t.gap+1)) (le_max_left c (t.used+w))
      (Nat.lt_of_succ_le (le_max_right _ _)) (le_max_right _ _) ho.1 x
    obtain ⟨hr,hp,hv,q,g,_⟩ := he
    have hs := scan_le a
    rw [Pool.scanCost,← h.lengths.gap] at hs
    have hl : min (t.gap+1) m*cursorWidth c + m*cursorWidth c ≤ 2*stop 0 m c :=
      hs.trans (by unfold stop base; omega)
    simp only [edit,wanted,h.image.gap_eq,h.image.tally_eq le_rfl,← h.lengths.gap,
      ← h.lengths.size,need,Nat.max_zero]
    exact ⟨hr,⟨q,g⟩,rfl,rfl,Nat.add_le_add hl hp,hv⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online
