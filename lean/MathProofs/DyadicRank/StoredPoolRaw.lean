import MathProofs.DyadicRank.StoredPoolFactor
import MathProofs.DyadicRank.StoredRawHost

/-! Use the original lengths to reserve space, even though repeated
targets disappear. The row file supplied to the recursion is exactly
the compact prefix written by the front end. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open Lookup (Packed)

def fromRaw (q n d a raw src names dir dst tmp out w : ℕ) (t : Shore) (b : Bank) : Result :=
  let u := Raw.run a raw src w b
  let z := factor q n d a src names dir dst tmp out w t u.bank
  (z.1,z.2.1,z.2.2.1,z.2.2.2.1,u.probes+z.2.2.2.2)

structure InputRows (N : Rows) (xs : List ℕ) (raw src names dir dst tmp out w top : ℕ)
    (b : Bank) : Prop where
  ids : Packed names w b xs
  rows : Packed raw w b (Emit.serial N xs)
  namesEnd : names+w*xs.length ≤ src
  rawEnd : raw+w*(Emit.serial N xs).length ≤ src
  compactEnd : Raw.limit src w xs.length (volume N xs) ≤ dir
  cells : ∀ x ∈ xs, dir+w*x+w ≤ dst
  wide : 0 < w
  fits : dir ≤ 2^w
  start : dir ≤ dst
  slots : dst+w*xs.length ≤ tmp
  buffer : tmp+w*(Emit.serial N xs).length ≤ out
  space : ceiling out w xs.length (volume N xs) ≤ top
  room : top ≤ b.size

variable {N : Rows} {t : Shore} {xs : List ℕ} {b : Bank}
  {q n raw src dir w names dst tmp out top : ℕ} [Fact q.Prime]

theorem prepare (h : InputRows N xs raw src names dir dst tmp out w top b) :
    let z := Raw.run xs.length raw src w b
    Ready (Raw.compact N) xs src names dir dst tmp out w top z.bank ∧
      Window src dir b z.bank ∧ z.probes ≤ Raw.fee w xs.length (volume N xs) := by
  have he : dir ≤ top := h.start.trans (((Nat.le_add_right ..).trans h.slots).trans
    (((Nat.le_add_right ..).trans h.buffer).trans ((Nat.le_add_right ..).trans h.space)))
  obtain ⟨_,hp,hu,hc⟩ := Raw.run_spec h.rows h.rawEnd (h.compactEnd.trans (he.trans h.room))
  have hv := Raw.compact_volume N xs
  refine ⟨⟨h.ids.keep hu (.inl h.namesEnd),hp,h.namesEnd.trans
    ((Nat.le_add_right ..).trans h.compactEnd),(Raw.output_end ..).trans h.compactEnd,
    h.cells,h.wide,h.fits,h.start,h.slots,le_trans ?_ h.buffer,le_trans ?_ h.space,
    h.room.trans_eq hu.size.symm⟩,hu.widen le_rfl h.compactEnd,hc⟩
  · rw [Emit.serial_length,Emit.serial_length]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left w (by omega)) _
  · unfold ceiling
    exact Nat.add_le_add_left (Nat.mul_le_mul_left w (by omega)) _

def fullPrice (q w d : ℕ) (N : Rows) (t : Shore) (xs : List ℕ) :=
  Raw.fee w xs.length (volume N xs) + price q w d (Raw.compact N) t xs

set_option maxHeartbeats 1000000 in
theorem fromRaw_spec (hd : xs.Nodup) (ht : t.2 ≤ n)
    (hq : q ≤ 2^w) (hw : t.2*xs.length ≤ 2^w)
    (h : InputRows N xs raw src names dir dst tmp out w top b) (d : ℕ) :
    let M := Raw.compact N
    let ys := (merge M (pick q) t d xs).chosen
    let z := fromRaw q n d xs.length raw src names dir dst tmp out w t b
    let A := panel (ZMod q) n N t xs
    let l := Project.frame M t xs ys out w
    let B : Matrix (Fin l.a) (Fin n) (ZMod q) := panel (ZMod q) n N t ys
    let c := z.2.2.2.1
    z.1 = ys.length ∧ z.1 = A.rank ∧ Packed dst w c ys ∧
      z.2.1 = (keys M t xs).length ∧ z.2.2.1 = (keys M t ys).length ∧
      Project.decode q xs.length l c * B = A ∧ Project.Matches l.base w l.m c B ∧
      Window src top b c ∧ z.2.2.2.2 ≤ fullPrice q w d N t xs := by
  obtain ⟨hr,hu,hc⟩ := prepare h
  obtain ⟨hz,hv,hf⟩ := factor_spec hd (Raw.compact_simple N xs) ht hq hw hr d
  unfold Correct at hz
  simp only [Raw.compact_panel] at hz
  obtain ⟨ha,hb,hp,hm,hk,he,hg⟩ := hz
  have hl : src ≤ dir := (Nat.le_add_right ..).trans h.compactEnd
  have hh : dir ≤ top := h.start.trans (((Nat.le_add_right ..).trans h.slots).trans
    (((Nat.le_add_right ..).trans h.buffer).trans ((Nat.le_add_right ..).trans h.space)))
  exact ⟨ha,hb,hp,hm,hk,he,hg,(hu.widen le_rfl hh).trans (hv.widen hl le_rfl),
    Nat.add_le_add hc hf⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
