import HasseWidthWords
import HasseWidthPackets

/-! Expand the independent width submission symbolically. There
are twelve packets for every input size. The first packet leaves out
both zero-length transfers when there are no size marks. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
open Replay.Batch
set_option maxHeartbeats 2500000

def setup (n : ℕ) : Row :=
  if n = 0 then [strip 1 5,strip 1 5,strip 1 9] else copy n ++ [strip 1 9]

def submission (m n : ℕ) : List Packet :=
  let x := m*(n+1)
  let cube := x*x*x
  [flat (setup n)] ++ product m (n+1) ++ [flat (copy x)] ++
    product x x ++ product (x*x) x ++
    [flat (doubleRow cube ++ doubleRow (2*cube) ++ doubleRow (4*cube) ++
      drains [x*x,x,x,n+1,m])]

theorem submission_zero (m : ℕ) : submission m 0 = plan m := by
  simp [submission,plan,setup]

private theorem flat_eq (bs : Row) : (flat bs).words = expand 0 bs := by
  change expand 0 bs ++ [] = _
  rw [List.append_nil]

private theorem strip_size (n z i : ℕ) : (strip n z).1.size i = n := by
  simp [strip,Span.size,Span.val]

private theorem strip_cons (i n z : ℕ) (bs : Row) :
    expand i (strip n z :: bs) = List.replicate n z ++ expand i bs := by
  rewrite [expand,List.flatMap_cons,strip_size]; rfl

private theorem expand_add (i : ℕ) (bs cs : Row) :
    expand i (bs ++ cs) = expand i bs ++ expand i cs := by
  rewrite [expand,List.flatMap_append]; rfl

private theorem copy_eq (i n : ℕ) : expand i (copy n) = Packed.copyWords n := by
  simp only [copy,strip_cons,Packed.copyWords,Packed.runWords,List.append_assoc]; rfl

private theorem setup_eq (n : ℕ) : expand 0 (setup n) = Packed.copyWords n ++ [9] := by
  unfold setup
  split
  · rename_i h
    subst n
    rfl
  · rewrite [expand_add,copy_eq]; rfl

private theorem double_eq (n : ℕ) : expand 0 (doubleRow n) = Packed.twiceWords n := by
  rw [doubleRow,expand_add,expand_add,copy_eq]
  simp only [strip_cons,Packed.twiceWords,Packed.runWords,List.append_assoc]; rfl

private theorem row_eq (i m : ℕ) :
    expand i (strip 1 39 :: copy m) = 39 :: Packed.copyWords m := by
  rewrite [strip_cons,copy_eq]; rfl

private theorem cycle_eq (n m : ℕ) :
    Packet.words (.cycle 5,⟨strip 1 39 :: copy m,n⟩) =
      Packed.turns n (39 :: Packed.copyWords m) := by
  simp only [Packet.words,Tile.expand,row_eq,Packed.turns]

theorem product_eq (n m : ℕ) (hn : 2 ≤ n) :
    (product n m).flatMap Packet.words = Packed.productWords n m := by
  have split (zs : List ℕ) : Packed.turns n zs =
      (zs ++ Packed.turns (n-2) zs) ++ zs := by
    have eq := Packed.turns_succ (1+(n-2)) zs
    rw [Packed.turns_add 1 (n-2),show 1+(n-2)+1 = n by omega] at eq
    have one : Packed.turns 1 zs = zs := List.append_nil _
    rwa [one] at eq
  simp only [product,List.flatMap_cons,List.flatMap_nil,List.append_nil,flat_eq,
    cycle_eq,expand_add,row_eq]
  simp only [strip_cons,Packed.productWords,split,Packed.runWords,List.append_assoc]; rfl

private theorem drains_eq (m n x : ℕ) :
    expand 0 (drains [x*x,x,x,n+1,m]) = Packed.runWords (x*x) 7 ++
      (Packed.runWords x 7 ++ (Packed.runWords x 7 ++
        (Packed.runWords (n+1) 7 ++ Packed.runWords m 7))) := by
  simp only [drains,List.flatMap_cons,List.flatMap_nil,expand_add,strip_cons,
    Packed.runWords,List.append_assoc]; rfl

/-- Reassemble the first, interior and final rows of each product.
No check on the paired machine occurs in this identity. -/
theorem submission_words (m n : ℕ) (hm : 2 ≤ m) :
    (submission m n).flatMap Packet.words = widthWords m n := by
  let x := m*(n+1)
  have hx : 2 ≤ x := hm.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hxx : 2 ≤ x*x := hx.trans (Nat.le_mul_of_pos_right _ (by omega))
  have four (y : ℕ) : 4*y = 2*(2*y) := by ring
  dsimp only [submission,widthWords]
  simp only [List.flatMap_append,List.flatMap_singleton,flat_eq,setup_eq,copy_eq,
    product_eq m (n+1) hm,product_eq (m*(n+1)) (m*(n+1)) hx,
    product_eq (m*(n+1)*(m*(n+1))) (m*(n+1)) hxx,expand_add,
    double_eq,drains_eq,four,List.append_assoc]

theorem plan_words (m : ℕ) (hm : 2 ≤ m) :
    (plan m).flatMap Packet.words = widthWords m 0 := by
  rw [← submission_zero]
  exact submission_words m 0 hm

end HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
