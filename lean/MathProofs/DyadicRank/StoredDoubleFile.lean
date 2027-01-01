import MathProofs.DyadicRank.StoredDoubleExtra

/-! Join the two streams at the cursor returned by the old rows.
The controller needs the vertex count but no degree or volume table. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open Emit (Produced Sent serial)
open Lookup (Packed)
open Label (source)
open StoredPad (hostList)

def file (n a src dst w : ℕ) (b : Bank) : Sent :=
  let u := front w (n+a) n src dst b
  Emit.combine u (back w n a n 0 (dst+w*u.count) u.bank)

variable {n w src dst : ℕ} {G : Route.Input n} {a : Fin n} {b : Bank}

theorem serial_append (N : Rows) (xs ys : List ℕ) :
    serial N (xs ++ ys) = serial N xs ++ serial N ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,serial,ih,List.append_assoc]

theorem split_file (G : Route.Input n) (a : Fin n) :
    serial (source (hostList G a)) (List.range (n+n)) =
      first G a (List.finRange n) ++ second G a (List.finRange n) := by
  rw [first,second,old_pos,extra_pos,pos_finRange,List.range_add,serial_append]

theorem source_size (G : Route.Input n) :
    (serial (source G) (List.range n)).length = n+Arena.entries G := by
  have hs : (List.finRange n).toFinset = Finset.univ := by ext x; simp
  rw [Emit.serial_length,List.length_range,← pos_finRange,volume,pos,List.map_map,
    ← List.sum_toFinset _ (List.nodup_finRange n),hs,Arena.entries]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  simp only [Function.comp_apply,source,dite_eq_left x.isLt,pos,List.length_map]

theorem entries (G : Route.Input n) (a : Fin n) (o : Order (Fin n)) :
    Arena.entries (hostList G a) = Arena.entries G + 2*n :=
  (Raw.positioned_volume (StoredPad.order o) (hostList G a)).symm.trans (Raw.expanded_volume o G a)

theorem file_spec (hp : Packed src w b (serial (source G) (List.range n)))
    (hd : src+w*(n+Arena.entries G) ≤ dst)
    (hr : dst+w*(serial (source (hostList G a)) (List.range (n+n))).length ≤ b.size)
    (hw : n+n ≤ 2^w) (hf : ∀ x, (G x).length+1 < 2^w) :
    Produced dst w b (n+Arena.entries G) (serial (source (hostList G a)) (List.range (n+n)))
      (file n a.val src dst w b) := by
  rw [split_file,List.length_append,Nat.mul_add] at hr
  rw [← source_size,← pos_finRange] at hd
  rw [← pos_finRange] at hp
  have hu := front_spec hp hd (a := a) (by omega) hw hf
  have ha := a.isLt
  rw [List.length_finRange,pos_finRange,source_size] at hu
  have hv := back_spec (w := w) (G := G) (a := a) (i := 0) (vs := List.finRange n)
    (dst := dst+w*(front w (n+a.val) n src dst b).count)
    (b := (front w (n+a.val) n src dst b).bank)
    (by rw [pos_finRange,List.length_finRange,List.range_eq_range']) (by omega)
    (by rw [hu.count,hu.window.size]; omega)
  rw [List.length_finRange] at hv
  rw [split_file]
  exact hu.join hv

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double
