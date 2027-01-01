import MathProofs.DyadicRank.StoredLabelInverse

/-! Rename one payload in place. Every target costs an input
read, an inverse lookup and a write of the new position. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window fetch put store_spec fetch_probes put_probes)
open Lookup (Packed)
open Pool (ptr)

def replace (tab w : ℕ) : ℕ → ℕ → Bank → Bank × ℕ
  | 0, _, b => (b,0)
  | m+1, src, b =>
    let x := fetch w src b
    let y := fetch w (tab+w*x.1.val) b
    let u := put w src y.1 b
    let v := replace tab w m (src+w) u.1
    (v.1,x.2+y.2+u.2+v.2)

variable {n tab w src : ℕ} {o : Order (Fin n)} {xs : List (Fin n)} {b : Bank}

theorem replace_spec (ht : Table o tab w b) (hp : Packed src w b (pos xs))
    (hd : tab+w*n ≤ src) (hr : src+w*xs.length ≤ b.size) :
    let z := replace tab w xs.length src b
    Window src (src+w*xs.length) b z.1 ∧
      Packed src w z.1 (xs.map (fun y => o.vertices.idxOf y)) ∧ z.2 = xs.length*(3*w) := by
  induction xs generalizing src b with
  | nil => exact ⟨Window.refl ..,by simp [Packed],(Nat.zero_mul _).symm⟩
  | cons x xs ih =>
    obtain ⟨he,hp'⟩ := Emit.packed_cons.mp (show Packed src w b (x.val :: pos xs) from hp)
    rw [List.length_cons,Nat.mul_succ] at hr
    obtain ⟨hu,pu⟩ := store_spec (a := b) (k := src) (fetch w (tab+w*x.val) b).1 (by omega)
    obtain ⟨hv,pv,cv⟩ := ih (ht.keep hu hd) (hp'.keep hu (.inr le_rfl))
      (by omega) (by rw [hu.size]; omega)
    simp only [List.length_cons,List.map_cons,replace,he,fetch_probes,put_probes]
    rw [Nat.mul_succ,show src+(w*xs.length+w) = src+w+w*xs.length by omega]
    refine ⟨(hu.widen le_rfl (Nat.le_add_right ..)).trans (hv.widen (Nat.le_add_right ..) le_rfl),
      Emit.packed_cons.mpr ⟨?_,pv⟩,?_⟩
    · exact (congrArg Fin.val ((hv.read (k := src) (w := w) (.inl le_rfl)).trans pu)).trans (ht x)
    · erw [cv,Nat.succ_mul xs.length]
      omega

def relabel (tab w : ℕ) : ℕ → ℕ → Bank → Bank × ℕ
  | 0, _, b => (b,0)
  | a+1, src, b =>
    let h := fetch w src b
    let u := replace tab w h.1.val (src+w) b
    let v := relabel tab w a (src+w+w*h.1.val) u.1
    (v.1,h.2+u.2+v.2)

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label
