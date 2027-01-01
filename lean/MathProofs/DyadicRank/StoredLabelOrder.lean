import MathProofs.DyadicRank.StoredLabelNames

/-! Gather rows in the supplied order, then replace the targets
in place using the inverse permutation. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open Lookup (Packed)
open Pool (ptr)

def orderRows (n perm dir tab dst w : ℕ) (b : Bank) :=
  let u := Pool.gatherRows dir w n perm dst b
  let v := scatter tab w n 0 perm u.1
  let z := relabel tab w n dst v.1
  (z.1,u.2+v.2+z.2)

variable {n perm dir tab dst top w : ℕ} {G : Route.Input n} {o : Order (Fin n)} {b : Bank}

theorem orderRows_spec (hi : Pool.Index (source G) (List.range n) dir w (dir+w*n) b)
    (hp : Packed perm w b (pos o.vertices)) (hf : n ≤ 2^w)
    (he : perm+w*n ≤ tab) (hl : dir+w*n ≤ tab) (hs : tab+w*n ≤ dst)
    (ht : dst+w*(n+Arena.entries G) ≤ top) (hr : top ≤ b.size) :
    let z := orderRows n perm dir tab dst w b
    Window tab top b z.1 ∧ Packed dst w z.1 (Emit.serial (Raw.positioned o G) (List.range n)) ∧
      z.2 ≤ w*(9*n+6*Arena.entries G) := by
  have ha : (pos o.vertices).length = n := by rw [pos,List.length_map,Arena.length_eq]
  have hb : pos o.vertices ⊆ List.range n := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr y.isLt
  have hv : volume (shuffled o G) (List.range n) = Arena.entries G :=
    (volume_eq ..).trans (Raw.positioned_volume ..)
  have hv' : volume (source G) (pos o.vertices) = Arena.entries G := by
    have h := congrArg List.length (serial_eq G o)
    rw [Emit.serial_length,Emit.serial_length,hv,ha,List.length_range] at h
    exact Nat.add_left_cancel h
  have hd : tab ≤ dst := (Nat.le_add_right ..).trans hs
  have hd' : dst ≤ top := (Nat.le_add_right ..).trans ht
  have h := Pool.gather_spec (hi.restrict hb) hp (dst := dst)
    (by rw [ha]; exact he.trans hd) (hl.trans hd) (by
      rw [Emit.serial_length,ha,hv']; exact ht.trans hr)
  rw [ha,hv',serial_eq] at h
  obtain ⟨hu,pu,cu⟩ := h
  have hp' := hp.keep hu (.inl (by rw [ha]; exact he.trans hd))
  have v := scatter_spec o.nodup hp' (i := 0) (tab := tab)
    (by rw [Arena.length_eq,zero_add]; exact hf) (hs.trans (hd'.trans (hr.trans_eq hu.size.symm)))
  rw [Arena.length_eq] at v
  obtain ⟨hw,pv,cv⟩ := v
  have e := (hu.widen hd (by rw [Emit.serial_length,List.length_range,hv]; exact ht)).trans
    (hw.widen le_rfl (hs.trans hd'))
  have z := rows_spec (o := o) (tab := tab)
    (fun x => (pv x (Arena.covered o x)).trans (Nat.zero_add _)) (pu.keep hw (.inr hs))
    (fun _ hx => List.mem_range.mp hx) hs (by
      rw [Emit.serial_length,List.length_range,hv,e.size]; exact ht.trans hr)
  rw [List.length_range,hv] at z
  obtain ⟨hz,pz,cz⟩ := z
  exact ⟨e.trans (hz.widen hd (by rw [Emit.serial_length,List.length_range,hv]; exact ht)),
    pz,(Nat.add_le_add (Nat.add_le_add cu cv.le) cz.le).trans_eq (by unfold Pool.gatherFee; ring)⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label
