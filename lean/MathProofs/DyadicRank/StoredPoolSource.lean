import MathProofs.DyadicRank.StoredPoolMerge
import MathProofs.DyadicRank.StoredPoolBuild

/-! Build a directory, run the source recursion, and use its
returned count and names to materialize the ordered basis file. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open Lookup (Packed)

def supply (q d a src names dir dst tmp out w : ℕ) (t : Shore) (b : Bank) : Emit.Sent :=
  let h := build a src names dir w b
  let u := descend q t dir tmp out w d a names dst h.1
  let v := gatherRows dir w u.count dst tmp u.bank
  ⟨u.count,v.1,h.2+u.probes+v.2⟩

def setup (w d a : ℕ) (N : Rows) (r : Run) :=
  a*(3*w) + layers w (d+1) r.level + gatherFee w r.chosen.length (volume N r.chosen)

structure Ready (N : Rows) (xs : List ℕ) (src names dir dst tmp out w top : ℕ) (b : Bank) : Prop where
  ids : Packed names w b xs
  rows : Packed src w b (Emit.serial N xs)
  namesEnd : names+w*xs.length ≤ dir
  fileEnd : src+w*(Emit.serial N xs).length ≤ dir
  cells : ∀ x ∈ xs, dir+w*x+w ≤ dst
  wide : 0 < w
  fits : dir ≤ 2^w
  start : dir ≤ dst
  slots : dst+w*xs.length ≤ tmp
  buffer : tmp+w*(Emit.serial N xs).length ≤ out
  space : ceiling out w xs.length (volume N xs) ≤ top
  room : top ≤ b.size

variable {N : Rows} {t : Shore} {xs : List ℕ} {b : Bank}
  {q n src dir w names dst tmp out top : ℕ} [Fact q.Prime]

set_option maxHeartbeats 1200000 in
theorem supply_spec (hd : xs.Nodup) (hn : simple N xs) (ht : t.2 ≤ n)
    (hq : q ≤ 2^w) (hw : t.2*xs.length ≤ 2^w)
    (h : Ready N xs src names dir dst tmp out w top b) (d : ℕ) :
    let r := merge N (pick q) t d xs
    let z := supply q d xs.length src names dir dst tmp out w t b
    z.count = r.chosen.length ∧ Project.Resident N xs r.chosen src tmp dst out w z.bank ∧
      Window dir top b z.bank ∧ z.probes ≤ setup w d xs.length N r := by
  intro r
  have h₁ : dst ≤ tmp := (Nat.le_add_right ..).trans h.slots
  have h₂ : tmp ≤ out := (Nat.le_add_right ..).trans h.buffer
  have h₃ : out ≤ top := (Nat.le_add_right ..).trans h.space
  have h₄ := h₁.trans (h₂.trans h₃)
  have hr : Room N t xs tmp out w top := ⟨h.buffer,h.space⟩
  obtain ⟨hi,wh,ch⟩ := build_spec hd h.ids h.rows h.namesEnd h.fileEnd h.cells
    h.wide h.fits h.start (h₄.trans h.room)
  have u := descend_spec hd hn ht hq hw hi (h.ids.keep wh (.inl h.namesEnd))
    (h.namesEnd.trans h.start) le_rfl h.slots hr (h.room.trans_eq wh.size.symm) d
  have hy := (merge_rank (q := q) hd hn ht d).1
  have he := (Nat.add_le_add_left (Nat.mul_le_mul_left w
    (hy.distinct.length_le_of_subset hy.subset)) dst).trans h.slots
  have hs := (hr.restrict hd hy.distinct hy.subset).file
  have wu := (wh.widen le_rfl h₄).trans (u.window.widen h.start le_rfl)
  obtain ⟨wv,pv,cv⟩ := gather_spec ((hi.keep u.window le_rfl).restrict hy.subset)
    u.packed he h₁ (hs.trans (h₃.trans (h.room.trans_eq wu.size.symm)))
  have wz := wu.trans (wv.widen (h.start.trans h₁) (hs.trans h₃))
  simp only [supply,u.count]
  exact ⟨rfl,⟨h.rows.keep wz (.inl h.fileEnd),pv,u.packed.keep wv (.inl he),
    h.fileEnd.trans (h.start.trans (h₁.trans h₂)),hs,he.trans h₂⟩,wz,
    Nat.add_le_add (Nat.add_le_add ch.le u.probes) cv⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
