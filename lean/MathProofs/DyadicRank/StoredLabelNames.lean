import MathProofs.DyadicRank.StoredLabelRows
import MathProofs.DyadicRank.StoredPoolGather

/-! Generate consecutive identifiers and retain them for the
later calls. The raw adjacency file itself needs no identifiers. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window fetch put store_spec put_probes)
open Lookup (Packed)
open Pool (ptr)

open Arena (narrow narrow_ok)

def numbers (w : ℕ) : ℕ → ℕ → ℕ → Bank → Bank × ℕ
  | 0, _, _, b => (b,0)
  | k+1, i, dst, b =>
    let u := put w dst (narrow w i) b
    let v := numbers w k (i+1) (dst+w) u.1
    (v.1,u.2+v.2)

variable {w k i dst : ℕ} {b : Bank}

theorem numbers_spec (hw : i+k ≤ 2^w) (hr : dst+w*k ≤ b.size) :
    let z := numbers w k i dst b
    Window dst (dst+w*k) b z.1 ∧ Packed dst w z.1 (List.range' i k) ∧ z.2 = w*k := by
  induction k generalizing i dst b with
  | zero => exact ⟨Window.refl ..,by simp [Packed],(Nat.mul_zero _).symm⟩
  | succ k ih =>
    rw [Nat.mul_succ] at hr
    obtain ⟨hu,pu⟩ := store_spec (a := b) (k := dst) (narrow w i) (by omega)
    obtain ⟨hv,pv,cv⟩ := ih (i := i+1) (dst := dst+w) (b := (put w dst (narrow w i) b).1)
      (by omega) (by rw [show (put w dst (narrow w i) b).1.size = b.size from hu.size]; omega)
    rw [numbers,Nat.mul_succ,show dst+(w*k+w) = dst+w+w*k by omega,List.range'_succ]
    refine ⟨(hu.widen le_rfl (Nat.le_add_right ..)).trans (hv.widen (Nat.le_add_right ..) le_rfl),
      Emit.packed_cons.mpr ⟨?_,pv⟩,?_⟩
    · exact (congrArg Fin.val ((hv.read (k := dst) (w := w) (.inl le_rfl)).trans pu)).trans
        (narrow_ok _ _ (by omega))
    · simp only [put_probes,cv]
      exact Nat.add_comm ..

def index (n src ids dir w : ℕ) (b : Bank) :=
  let u := numbers w n 0 ids b
  let v := Pool.build n src ids dir w u.1
  (v.1,u.2+v.2)

variable {n src ids dir : ℕ} {G : Route.Input n}

theorem index_spec (hp : Packed src w b (Emit.serial (source G) (List.range n)))
    (he : src+w*(Emit.serial (source G) (List.range n)).length ≤ ids)
    (hf : n ≤ 2^w) (hw : 0 < w) (hl : ids+w*n ≤ dir)
    (hb : dir ≤ 2^w) (hr : dir+w*n ≤ b.size) :
    let z := index n src ids dir w b
    Window ids (dir+w*n) b z.1 ∧ Packed ids w z.1 (List.range n) ∧
      Pool.Index (source G) (List.range n) dir w (dir+w*n) z.1 ∧ z.2 = w*(4*n) := by
  have h : dir ≤ dir+w*n := Nat.le_add_right ..
  obtain ⟨hu,pu,cu⟩ := numbers_spec (i := 0) (by simpa using hf) (hl.trans (h.trans hr))
  rw [← List.range_eq_range'] at pu
  have hv := Pool.build_spec List.nodup_range pu (hp.keep hu (.inl he))
    (by rw [List.length_range]; exact hl) (he.trans ((Nat.le_add_right ..).trans hl))
    (fun x hx => inside dir w (⟨x,List.mem_range.mp hx⟩ : Fin n)) hw hb h (hr.trans_eq hu.size.symm)
  rw [List.length_range] at hv
  obtain ⟨hi,wh,ch⟩ := hv
  exact ⟨(hu.widen le_rfl (hl.trans h)).trans (wh.widen ((Nat.le_add_right ..).trans hl) le_rfl),
    pu.keep wh (.inl (by rw [List.length_range]; exact hl)),hi,
    (congrArg₂ (· + ·) cu ch).trans (by ring)⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label
