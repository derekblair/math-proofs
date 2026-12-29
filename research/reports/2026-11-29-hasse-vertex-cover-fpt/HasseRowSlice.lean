import HasseTileIndex

/-! Cut a compressed row at a word offset. Omit zero lengths so
that the constant fragments are still suitable for grouped folds.
Whole rows to the right retain their slopes with a new origin. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.TileSlice
open Replay.Batch
set_option maxHeartbeats 1000000

private def put (n z : ℕ) (bs : Row) : Row :=
  if n = 0 then bs else (⟨n,0⟩,z) :: bs

private theorem put_eq (n z : ℕ) (bs : Row) :
    expand 0 (put n z bs) = List.replicate n z ++ expand 0 bs := by
  by_cases h : n = 0
  · simp [put,h]
  · simp [put,h,expand,Span.size,Span.val]

def front (i : ℕ) : Row → ℕ → Row
  | [],_ => []
  | b :: bs,j => put (min j (b.1.size i)) b.2 (front i bs (j-b.1.size i))

def back (i : ℕ) : Row → ℕ → Row
  | [],_ => []
  | b :: bs,j => put (b.1.size i-j) b.2 (back i bs (j-b.1.size i))

theorem front_eq (i : ℕ) (bs : Row) (j : ℕ) :
    expand 0 (front i bs j) = (expand i bs).take j := by
  induction bs generalizing j with
  | nil => simp [expand,front]
  | cons b bs ih =>
    change _ = (List.replicate (b.1.size i) b.2 ++ expand i bs).take j
    rw [front,put_eq,ih,List.take_append,List.take_replicate,List.length_replicate]

theorem back_eq (i : ℕ) (bs : Row) (j : ℕ) :
    expand 0 (back i bs j) = (expand i bs).drop j := by
  induction bs generalizing j with
  | nil => simp [expand,back]
  | cons b bs ih =>
    change _ = (List.replicate (b.1.size i) b.2 ++ expand i bs).drop j
    rw [back,put_eq,ih,List.drop_append,List.drop_replicate,List.length_replicate]

def shift (bs : Row) (k : ℕ) : Row :=
  bs.map fun b => (⟨b.1.val k,b.1.slope⟩,b.2)

theorem shift_eq (bs : Row) (k i : ℕ) :
    expand i (shift bs k) = expand (k+i) bs := by
  have size (a : Span) : (Span.mk (a.val k) a.slope).size i = a.size (k+i) := by
    change (a.base + (k : ℤ)*a.slope + (i : ℤ)*a.slope).toNat =
      (a.base + ((k+i : ℕ) : ℤ)*a.slope).toNat
    rw [Nat.cast_add,add_mul,add_assoc]
  simp only [shift,expand,List.flatMap_map,size]

theorem divide (bs : Row) (i n : ℕ) :
    (Tile.mk bs (i+n)).expand =
      (Tile.mk bs i).expand ++ (Tile.mk (shift bs i) n).expand := by
  simp only [Tile.expand,List.range_add,List.flatMap_append,List.flatMap_map,
    shift_eq]

end HasseCounting.Stack.SampleSweep.Segment.Witness.TileSlice
