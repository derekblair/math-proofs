import MathProofs.DyadicRank.MomentStreamSweep

/-! Conservation of the input position and the meter. A hit changes
only the dictionary write count. The proof never assumes sorted rows. -/
noncomputable section
namespace DyadicRank.MomentStream
open Batch (bits)
open MomentSep.Marks (hits)
open Route (Input)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n A k e : ℕ} {b : Bank}

theorem fold (N : Input n) (xs seen : List (Fin n)) (t : State n A)
    (ha : n*bits n < 2^A) (hf : Fresh t.stamps xs) (hd : xs.Nodup)
    (hp : t.pos = addr A k) (hv : Valid t.table seen)
    (hr : Reads A b k (stream N xs)) (hl : raw N xs ≤ e) :
    Done (xs.foldl (visit b e) t) (k+(raw N xs+xs.length)*bits n)
      (seen ++ hits N xs) (t.cost+bill A (bits n) xs.length (raw N xs) (hits N xs).length) := by
  induction xs generalizing seen t k with
  | nil =>
    simp only [raw,List.map_nil,List.sum_nil,List.length_nil,hits,List.filter_nil,
      List.append_nil,List.foldl_nil,bill,zero_add,zero_mul,add_zero]
    exact ⟨hp,hv,rfl⟩
  | cons x xs ih =>
    have hraw : raw N (x::xs) = (N x).length+raw N xs := by
      simp only [raw,List.map_cons,List.sum_cons]
    rw [hraw] at hl
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hd
    obtain ⟨hf',hr',hp',hv',hc'⟩ :=
      finish_step N x xs seen t ha hf hx hp hv hr (by omega : (N x).length ≤ e)
    have hu := ih _ _ hf' ht hp' hv' hr' (by omega)
    have hj : hits N (x::xs) = hits N [x] ++ hits N xs := by
      change hits N ([x] ++ xs) = _
      unfold hits
      rw [List.filter_append]
    rw [List.foldl_cons,hraw,hj,List.length_cons,List.length_append,← List.append_assoc]
    rw [hc'] at hu
    have hk : k+((N x).length+1)*bits n+(raw N xs+xs.length)*bits n =
        k+((N x).length+raw N xs+(xs.length+1))*bits n := by ring
    rw [hk] at hu
    convert hu using 1
    unfold rowCost bill
    ring

end DyadicRank.MomentStream
