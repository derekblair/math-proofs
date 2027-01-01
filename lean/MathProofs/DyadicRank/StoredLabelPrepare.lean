import MathProofs.DyadicRank.StoredLabelOrder
import MathProofs.DyadicRank.StoredPoolHost

/-! The starting bank contains just a length-prefixed list per
original vertex and the permutation. Leave the consecutive names
and a second directory for extracting arbitrary source pools. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open Lookup (Packed)
open Pool (ptr)

def prepare (n src perm ids dir tab dst idx w : ℕ) (b : Bank) :=
  let u := index n src ids dir w b
  let v := orderRows n perm dir tab dst w u.1
  let z := Pool.build n dst ids idx w v.1
  (z.1,u.2+v.2+z.2)

structure Start {n : ℕ} (G : Route.Input n) (o : Order (Fin n))
    (src perm ids dir tab dst idx w : ℕ) (b : Bank) : Prop where
  rows : Packed src w b (Emit.serial (source G) (List.range n))
  order : Packed perm w b (pos o.vertices)
  rowsEnd : src+w*(Emit.serial (source G) (List.range n)).length ≤ ids
  permEnd : perm+w*n ≤ ids
  wide : 0 < w
  count : n ≤ 2^w
  namesEnd : ids+w*n ≤ dir
  firstEnd : dir+w*n ≤ tab
  inverseEnd : tab+w*n ≤ dst
  fileEnd : dst+w*(n+Arena.entries G) ≤ idx
  fits : idx ≤ 2^w
  room : idx+w*n ≤ b.size

variable {n src perm ids dir tab dst idx w : ℕ} {G : Route.Input n} {o : Order (Fin n)} {b : Bank}

set_option maxHeartbeats 1200000 in
theorem prepare_spec (h : Start G o src perm ids dir tab dst idx w b) :
    let z := prepare n src perm ids dir tab dst idx w b
    Window ids (idx+w*n) b z.1 ∧ Packed ids w z.1 (List.range n) ∧
      Pool.Index (Raw.positioned o G) (List.range n) idx w (idx+w*n) z.1 ∧
      z.2 ≤ w*(16*n+6*Arena.entries G) := by
  have h₁ : ids ≤ dir := (Nat.le_add_right ..).trans h.namesEnd
  have h₂ : dir ≤ tab := (Nat.le_add_right ..).trans h.firstEnd
  have h₃ : tab ≤ dst := (Nat.le_add_right ..).trans h.inverseEnd
  have h₄ : dst ≤ idx := (Nat.le_add_right ..).trans h.fileEnd
  have h₅ : idx ≤ idx+w*n := Nat.le_add_right ..
  have hl := h₂.trans (h₃.trans h₄)
  obtain ⟨hu,pu,hi,cu⟩ := index_spec h.rows h.rowsEnd h.count h.wide h.namesEnd
    (hl.trans h.fits) (h.firstEnd.trans (h₃.trans (h₄.trans (h₅.trans h.room))))
  have hp := h.order.keep hu (.inl (by rw [pos,List.length_map,Arena.length_eq]; exact h.permEnd))
  obtain ⟨hv,pv,cv⟩ := orderRows_spec hi hp h.count (h.permEnd.trans (h₁.trans h₂))
    h.firstEnd h.inverseEnd h.fileEnd (h₅.trans (h.room.trans_eq hu.size.symm))
  have hh := (hu.widen le_rfl (h.firstEnd.trans (h₃.trans h₄))).trans
    (hv.widen (h₁.trans h₂) le_rfl)
  have pn := pu.keep hv (.inl (by rw [List.length_range]; exact h.namesEnd.trans h₂))
  have he : ids+w*(List.range n).length ≤ idx := by
    rw [List.length_range]; exact h.namesEnd.trans hl
  have hz := Pool.build_spec List.nodup_range pn pv he (by
    rw [Emit.serial_length,List.length_range,Raw.positioned_volume]; exact h.fileEnd)
    (fun x hx => inside idx w (⟨x,List.mem_range.mp hx⟩ : Fin n))
    h.wide h.fits h₅ (h.room.trans_eq hh.size.symm)
  rw [List.length_range] at hz
  obtain ⟨hz',wz,cz⟩ := hz
  exact ⟨(hh.widen le_rfl h₅).trans (wz.widen (h₁.trans hl) le_rfl),
    pn.keep wz (.inl he),hz',(Nat.add_le_add (Nat.add_le_add cu.le cv) cz.le).trans_eq (by ring)⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label
