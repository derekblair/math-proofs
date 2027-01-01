import MathProofs.DyadicRank.StoredDoubleCopy

/-! Extend each old row by one occurrence. The new target is the
extra copy of the anchor, in original vertex numbering. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank fetch fetch_probes)
open Lookup (Packed)
open Emit (Produced Sent serial)
open Label (source)
open StoredPad (old extra hostList)

def front (w y : ℕ) : ℕ → ℕ → ℕ → Bank → Sent
  | 0, _, _, b => ⟨0,b,0⟩
  | k+1, src, dst, b =>
    let h := fetch w src b
    let u := word w dst (h.1.val+1) b
    let v := word w (dst+w) y u.bank
    let z := copy w h.1.val (src+w) (dst+w+w) v.bank
    let t := front w y k (src+w+w*h.1.val) (dst+w+w+w*h.1.val) z.bank
    Emit.extra h.2 (Emit.combine u (Emit.combine v (Emit.combine z t)))

variable {n w src dst : ℕ} {G : Route.Input n} {a : Fin n} {vs : List (Fin n)} {b : Bank}

theorem old_pos (xs : List (Fin n)) : pos (xs.map old) = pos xs := by
  rw [pos,List.map_map]
  rfl

theorem extra_pos (xs : List (Fin n)) : pos (xs.map extra) = (pos xs).map (n+·) := by
  simp only [pos,List.map_map]
  rfl

def first (G : Route.Input n) (a : Fin n) (vs : List (Fin n)) :=
  serial (source (hostList G a)) (pos (vs.map old))

theorem first_cons (G : Route.Input n) (a x : Fin n) (vs : List (Fin n)) :
    first G a (x :: vs) =
      [(G x).length+1] ++ ([n+a.val] ++ (pos (G x) ++ first G a vs)) := by
  change serial _ ((old x).val :: pos (vs.map old)) = _
  rw [serial,source,dite_eq_left (old x).isLt,StoredPad.old_row]
  change ( (extra a).val :: pos ((G x).map old)).length ::
    (((extra a).val :: pos ((G x).map old)) ++ _) = _
  rw [old_pos,List.length_cons,show (pos (G x)).length = (G x).length from List.length_map _]
  rfl

theorem source_cons (G : Route.Input n) (x : Fin n) (vs : List (Fin n)) :
    serial (source G) (pos (x :: vs)) =
      (G x).length :: (pos (G x) ++ serial (source G) (pos vs)) := by
  change serial _ (x.val :: pos vs) = _
  rw [serial,source,dite_eq_left x.isLt]
  rw [show (pos (G x)).length = (G x).length from List.length_map _]

set_option maxHeartbeats 1000000 in
theorem front_spec (hp : Packed src w b (serial (source G) (pos vs)))
    (hd : src+w*(serial (source G) (pos vs)).length ≤ dst)
    (hr : dst+w*(first G a vs).length ≤ b.size)
    (hw : n+n ≤ 2^w) (hf : ∀ x, (G x).length+1 < 2^w) :
    Produced dst w b (serial (source G) (pos vs)).length (first G a vs)
      (front w (n+a.val) vs.length src dst b) := by
  induction vs generalizing src dst b with
  | nil => exact Emit.empty ..
  | cons x vs ih =>
    have hl : (pos (G x)).length = (G x).length := List.length_map _
    rw [source_cons] at hp hd
    obtain ⟨he,hs⟩ := Emit.packed_cons.mp hp
    obtain ⟨hx,ht⟩ := Emit.packed_append.mp hs
    rw [hl] at ht
    rw [List.length_cons,List.length_append,hl,Nat.mul_succ,Nat.mul_add] at hd
    simp only [first_cons,List.length_append,List.length_singleton,hl,Nat.mul_add,Nat.mul_one] at hr
    have hu := word_spec (dst := dst) (b := b) (hf x) (by omega)
    have hv := word_spec (dst := dst+w) (b := (word w dst ((G x).length+1) b).bank)
      (show n+a.val < 2^w by omega) (by rw [hu.window.size]; omega)
    have hz := copy_spec ((hx.keep hu.window (.inl (by rw [hl]; omega))).keep hv.window (.inl (by rw [hl]; omega)))
      (dst := dst+w+w) (by rw [hl]; omega) (by rw [hv.window.size,hu.window.size,hl]; omega)
    rw [hl] at hz
    have ht' := ((ht.keep hu.window (.inl (by omega))).keep hv.window (.inl (by omega))).keep
      hz.window (.inl (by omega))
    have hu' := ih ht' (dst := dst+w+w+w*(G x).length) (by omega)
      (by rw [hz.window.size,hv.window.size,hu.window.size]; omega)
    simp only [source_cons,first_cons,List.length_cons,List.length_append,hl,front,he,fetch_probes]
    exact (prepend hu (prepend hv (hz.join hu'))).header

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double
