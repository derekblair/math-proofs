import MathProofs.DyadicRank.StoredRawSift

/-! Copy one payload, sort the copy, and compact it in place. The
spare run immediately follows the copy. Only the compact prefix
survives into the next row. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window fetch put store_spec fetch_probes put_probes)
open Arena (Word narrow narrow_ok)
open Lookup (Packed)
open Emit (Sent packed_cons)

def fee (w a v : ℕ) := w*(2*a + (5+6*Batch.bits v)*v)

def payload (src dst w m : ℕ) (b : Bank) : Sent :=
  let u := Sort.combine w src src dst m 0 b
  let v := Sort.divide w (dst+w*m) (Batch.bits m) dst m u.1
  let z := scan w m 0 dst dst v.1
  ⟨z.count,z.bank,u.2+v.2+z.probes⟩

variable {src dst w : ℕ} {b : Bank} {js : List ℕ}

theorem payload_spec (hp : Packed src w b js) (hd : src+w*js.length ≤ dst)
    (hr : dst+w*js.length+w*js.length ≤ b.size) :
    let z := payload src dst w js.length b
    z.count = (clean js).length ∧ Packed dst w z.bank (clean js) ∧
      Window dst (dst+w*js.length+w*js.length) b z.bank ∧ z.probes ≤ fee w 0 js.length := by
  have hd' : dst+w*js.length ≤ dst+w*js.length+w*js.length := Nat.le_add_right ..
  obtain ⟨hu,hx,cx⟩ := Sort.copy_spec hp (hd'.trans hr) (.inl hd)
  obtain ⟨hv,hy,cy⟩ := Sort.divide_spec hx le_rfl (hr.trans_eq hu.size.symm)
    (k := Batch.bits js.length) (clog_cover js.length)
  have he : (orderedKeys js).length = js.length := List.length_mergeSort _
  have hs := scan_spec hy le_rfl (by rw [he,hv.window.size,hu.size]; exact hd'.trans hr) 0
  rw [he] at hs
  have hl := Nat.mul_le_mul_left w (clean_le js)
  refine ⟨hs.count,hs.packed,?_,?_⟩
  · exact ((hu.widen le_rfl hd').trans hv.window).trans
      (hs.window.widen le_rfl ((Nat.add_le_add_left hl _).trans hd'))
  · have c := hs.probes.trans_le (Nat.mul_le_mul_left w
      (Nat.add_le_add_left (clean_le js) js.length))
    exact (Nat.add_le_add (Nat.add_le_add cx cy) c).trans_eq (by unfold fee; ring)

/-- Count includes the length word. Write it only after the payload has been scanned. -/
def row (src dst w : ℕ) (b : Bank) (h : Word w × ℕ) : Sent :=
  let u := payload (src+w) (dst+w) w h.1.val b
  let v := put w dst (narrow w u.count) u.bank
  ⟨u.count+1,v.1,h.2+u.probes+v.2⟩

theorem row_spec (he : (fetch w src b).1.val = js.length) (hp : Packed (src+w) w b js)
    (hd : src+w+w*js.length ≤ dst) (hr : dst+w+w*js.length+w*js.length ≤ b.size) :
    let z := row src dst w b (fetch w src b)
    z.count = (clean js).length+1 ∧ Packed dst w z.bank ((clean js).length :: clean js) ∧
      Window dst (dst+w+w*js.length+w*js.length) b z.bank ∧ z.probes ≤ fee w 1 js.length := by
  obtain ⟨hc,hx,hw,hf⟩ := payload_spec (dst := dst+w) hp (by omega) hr
  have hl : (clean js).length < 2^w :=
    (clean_le js).trans_lt (he.symm.trans_lt (fetch w src b).1.isLt)
  let u := payload (src+w) (dst+w) w js.length b
  obtain ⟨hv,hz⟩ := store_spec (a := u.bank) (k := dst) (narrow w (clean js).length)
    (by rw [show u.bank.size = b.size from hw.size]; omega)
  simp only [row,he,hc,fetch_probes,put_probes]
  refine ⟨trivial,packed_cons.mpr ⟨(congrArg Fin.val hz).trans (narrow_ok _ _ hl),
    hx.keep hv (.inr le_rfl)⟩,?_,?_⟩
  · exact (hw.widen (Nat.le_add_right ..) le_rfl).trans (hv.widen le_rfl (by omega))
  · exact (Nat.add_le_add_right (Nat.add_le_add_left hf w) w).trans_eq (by unfold fee; ring)

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw
