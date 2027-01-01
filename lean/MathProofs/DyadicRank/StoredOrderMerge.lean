import MathProofs.DyadicRank.StoredOrderMergeHead

/-! The merge writes each output to the same bank that supplies
the next two heads. The unused parts of the bank are preserved.
An empty right run gives a copy at any disjoint destination. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort
open Sieve.Pinned.Discovery.Bitmap.Slab
open Arena (Word)
open Lookup (Packed)

def drain (w : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bank → Bank × ℕ
  | 0, _, _, _, _, _, z => (z,0)
  | k+1, src, mid, dst, a, b, z =>
    let h := choose w src mid z a b
    let t := put w dst h.head z
    let r := drain w k h.left h.right (dst+w) h.a h.b t.1
    (r.1,h.probes + t.2 + r.2)

def combine (w src mid dst a b : ℕ) (z : Bank) : Bank × ℕ :=
  drain w (a+b) src mid dst a b z

variable {w src mid dst stop k : ℕ} {z u : Bank} {xs ys : List ℕ}

theorem Segment.advance (hx : Segment w src dst stop z xs)
    (e : Window dst (dst+w) z u) (h : dst+w ≤ stop) :
    Segment w src (dst+w) stop u xs := by
  have ha := hx.apart
  exact ⟨hx.loaded.keep e (by omega),by omega⟩

theorem placed {v : Word w} (hr : (fetch w dst z).1 = v) (e : Window (dst+w) stop z u)
    (ht : Packed (dst+w) w u xs) : Packed dst w u (v.val :: xs) := by
  intro i hi
  cases i with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,List.getElem_cons_zero]
    exact congrArg Fin.val ((e.read (k := dst) (w := w) (Or.inl (le_refl _))).trans hr)
  | succ i =>
    rw [List.getElem_cons_succ,Nat.mul_succ,show dst + (w*i+w) = dst+w+w*i by omega]
    exact ht i (by simpa using hi)

theorem drain_spec (hx : Segment w src dst stop z xs) (hy : Segment w mid dst stop z ys)
    (hk : xs.length + ys.length = k) (he : dst + w*k = stop) (hr : stop ≤ z.size) :
    let t := drain w k src mid dst xs.length ys.length z
    Window dst stop z t.1 ∧ Packed dst w t.1 (xs.merge ys (fun x y => x ≤ y)) ∧
      t.2 ≤ k*(3*w) := by
  induction k generalizing src mid dst z xs ys with
  | zero =>
    refine ⟨Window.refl ..,?_,Nat.zero_le _⟩
    intro i hi
    rw [List.length_merge,hk] at hi
    omega
  | succ k ih =>
    obtain ⟨l,r,hl,hr',ha,hb,hp,hm⟩ := choose_spec hx hy (by omega)
    have hn := congrArg List.length hm
    rw [List.length_merge,List.length_cons,List.length_merge] at hn
    rw [Nat.mul_succ] at he
    have hu : dst+w ≤ stop := by omega
    let h := choose w src mid z xs.length ys.length
    change h.probes ≤ 2*w at hp
    obtain ⟨ew,er⟩ := store_spec (a := z) (k := dst) h.head (hu.trans hr)
    change Window dst (dst+w) z (put w dst h.head z).1 at ew
    obtain ⟨eh,et,ep⟩ := ih (hl.advance ew hu) (hr'.advance ew hu)
      (by omega) (by omega) (hr.trans_eq ew.size.symm)
    rw [drain]
    dsimp only
    rw [ha,hb,hm,put_probes,Nat.succ_mul]
    refine ⟨(ew.widen (le_refl _) hu).trans
      (eh.widen (Nat.le_add_right ..) (le_refl _)),placed er eh et,?_⟩
    exact (Nat.add_le_add (show h.probes + w ≤ 3*w by omega) ep).trans_eq (Nat.add_comm ..)

theorem combine_spec (hx : Packed src w z xs) (hy : Packed mid w z ys)
    (hr : dst+w*(xs.length+ys.length) ≤ z.size)
    (hl : src+w*xs.length ≤ dst ∨ dst+w*(xs.length+ys.length) ≤ src)
    (hh : mid+w*ys.length ≤ dst ∨ dst+w*(xs.length+ys.length) ≤ mid) :
    let u := combine w src mid dst xs.length ys.length z
    Window dst (dst+w*(xs.length+ys.length)) z u.1 ∧
      Packed dst w u.1 (xs.merge ys (fun x y => x ≤ y)) ∧
      u.2 ≤ (xs.length+ys.length)*(3*w) :=
  drain_spec ⟨hx,hl⟩ ⟨hy,hh⟩ rfl rfl hr

theorem copy_spec (hx : Packed src w z xs) (hr : dst+w*xs.length ≤ z.size)
    (hl : src+w*xs.length ≤ dst ∨ dst+w*xs.length ≤ src) :
    let u := combine w src src dst xs.length 0 z
    Window dst (dst+w*xs.length) z u.1 ∧ Packed dst w u.1 xs ∧ u.2 ≤ xs.length*(3*w) := by
  have hy : Packed src w z [] := by intro i hi; simp at hi
  simpa only [List.length_nil,Nat.add_zero,List.merge_right] using
    combine_spec hx hy (dst := dst) hr hl (by
      simp only [List.length_nil,Nat.mul_zero,Nat.add_zero]
      omega)

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort
