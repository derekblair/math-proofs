import MathProofs.DyadicRank.StoredDoubleOld

/-! Read a permutation entry once and write both of its images.
The suffix is completed before the two current positions are filled. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window fetch fetch_probes put put_probes store_spec)
open Lookup (Packed)
open Arena (narrow narrow_ok)

def twin (n w : ℕ) : ℕ → ℕ → ℕ → ℕ → Bank → Bank × ℕ
  | 0, _, _, _, b => (b,0)
  | k+1, src, l, r, b =>
    let t := twin n w k (src+w) (l+w) (r+w) b
    let x := fetch w src t.1
    let u := put w l x.1 t.1
    let v := put w r (narrow w (n+x.1.val)) u.1
    (v.1,t.2+x.2+u.2+v.2)

variable {n w src l r : ℕ} {vs : List (Fin n)} {b : Bank} {o : Order (Fin n)}

set_option maxHeartbeats 800000 in
theorem twin_spec (hp : Packed src w b (pos vs)) (hw : n+n ≤ 2^w)
    (hd : src+w*vs.length ≤ l) (hl : l+w*vs.length ≤ r) (hr : r+w*vs.length ≤ b.size) :
    let z := twin n w vs.length src l r b
    Window l (r+w*vs.length) b z.1 ∧ Packed l w z.1 (pos vs) ∧
      Packed r w z.1 ((pos vs).map (n+·)) ∧ z.2 = w*(3*vs.length) := by
  induction vs generalizing src l r b with
  | nil => exact ⟨Window.refl ..,by simp [Packed,pos],by simp [Packed,pos],by simp [twin]⟩
  | cons x vs ih =>
    obtain ⟨he,hp'⟩ := Emit.packed_cons.mp (show Packed src w b (x.val :: pos vs) from hp)
    rw [List.length_cons,Nat.mul_succ] at hd hl hr
    obtain ⟨ht,pt,qt,ct⟩ := ih hp' (l := l+w) (r := r+w) (by omega) (by omega) (by omega)
    let t := twin n w vs.length (src+w) (l+w) (r+w) b
    have hx : (fetch w src t.1).1.val = x.val :=
      (congrArg Fin.val (ht.read (k := src) (w := w) (.inl (by omega)))).trans he
    obtain ⟨hu,pu⟩ := store_spec (a := t.1) (k := l) (fetch w src t.1).1
      (by rw [show t.1.size = b.size from ht.size]; omega)
    obtain ⟨hv,pv⟩ := store_spec (a := (put w l (fetch w src t.1).1 t.1).1) (k := r)
      (narrow w (n+(fetch w src t.1).1.val)) (by erw [hu.size,show t.1.size = b.size from ht.size]; omega)
    rw [List.length_cons,twin,Nat.mul_succ]
    refine ⟨((ht.widen (Nat.le_add_right ..) (by omega)).trans (hu.widen le_rfl (by omega))).trans
      (hv.widen (by omega) (by omega)),Emit.packed_cons.mpr ⟨?_,?_⟩,
      Emit.packed_cons.mpr ⟨?_,?_⟩,?_⟩
    · exact (congrArg Fin.val ((hv.read (k := l) (w := w) (.inl (by omega))).trans pu)).trans hx
    · exact (pt.keep hu (.inr le_rfl)).keep hv (.inl (by rw [pos,List.length_map]; omega))
    · exact (congrArg Fin.val pv).trans ((narrow_ok _ _ (by omega)).trans (congrArg (n+·) hx))
    · exact (qt.keep hu (.inr (by omega))).keep hv (.inr le_rfl)
    · simp only [put_probes,fetch_probes,ct]
      ring

theorem order_spec (hp : Packed src w b (pos o.vertices)) (hw : n+n ≤ 2^w)
    (hd : src+w*n ≤ l) (hr : l+w*(n+n) ≤ b.size) :
    let z := twin n w n src l (l+w*n) b
    Window l (l+w*(n+n)) b z.1 ∧ Packed l w z.1 (pos (StoredPad.order o).vertices) ∧
      z.2 = w*(3*n) := by
  rw [Nat.mul_add,← Nat.add_assoc] at hr ⊢
  have h := twin_spec hp hw (r := l+w*n) (l := l) (by rwa [Arena.length_eq])
    (by rw [Arena.length_eq]) (by rwa [Arena.length_eq])
  rw [Arena.length_eq] at h
  have e : pos (StoredPad.order o).vertices = pos o.vertices ++ (pos o.vertices).map (n+·) := by
    change pos (o.vertices.map StoredPad.old ++ o.vertices.map StoredPad.extra) = _
    have e : pos (o.vertices.map StoredPad.old ++ o.vertices.map StoredPad.extra) =
        pos (o.vertices.map StoredPad.old) ++ pos (o.vertices.map StoredPad.extra) := by
      rw [pos,List.map_append]; rfl
    rw [e,old_pos,extra_pos]
  intro z
  rw [e,Emit.packed_append,show (pos o.vertices).length = n by rw [pos,List.length_map,Arena.length_eq]]
  exact ⟨h.1,⟨h.2.1,h.2.2.1⟩,h.2.2.2⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double
