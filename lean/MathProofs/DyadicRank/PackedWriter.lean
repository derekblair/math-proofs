import MathProofs.DyadicRank.PackedMeter

/-! Specialize the affine meter to the instruction template. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Packed
open Arena (narrow)
open Template (program slope build_size)
open Tape.Ram (room)
variable {n L : ℕ}

theorem high_program (p : ℕ) (js : List (Job n)) :
    high (program p).length (slope (program p)) js = room id (trees p js) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change _ = max ((build p j).size+1) (room id (trees p js))
    rw [high,build_size,ih]

theorem appendJob_spec (p : ℕ) (a : Builder n L) (j : Job n)
    (hh : a.count.val+1 < 2^headWidth n) (hd : a.used.val+j.2.length < 2^dataWidth n)
    (ht : (build p j).size+1 < 2^L) :
    let z := appendJob (program p).length (slope (program p)) a j
    z.table.headers.toList = a.table.headers.toList ++
      [packHead (n := n) (j.1,narrow (dataWidth n) (a.used.val+j.2.length))] ∧
    z.table.images.toList = a.table.images.toList ++ j.2 ∧
    z.count.val = a.count.val+1 ∧ z.used.val = a.used.val+j.2.length ∧
    z.peak.val = max a.peak.val ((build p j).size+1) ∧
    z.fee = a.fee+j.2.length*imageRate n L+jobRate n L := by
  rw [build_size] at ht ⊢
  exact appendJob_at _ _ a j hh hd ht

theorem write_spec (p : ℕ) (js : List (Job n)) (a : Builder n L)
    (hh : a.count.val+js.length < 2^headWidth n)
    (hd : a.used.val+(contents js).length < 2^dataWidth n)
    (ht : room id (trees p js) < 2^L) :
    let z := write (program p).length (slope (program p)) js a
    z.table.headers.toList = a.table.headers.toList ++ directory a.used.val js ∧
    z.table.images.toList = a.table.images.toList ++ contents js ∧
    z.count.val = a.count.val+js.length ∧ z.used.val = a.used.val+(contents js).length ∧
    z.peak.val = max a.peak.val (room id (trees p js)) ∧
    z.fee = a.fee+packCost n L js.length (contents js).length := by
  rw [← high_program] at ht ⊢
  exact write_at _ _ js a hh hd ht

end DyadicRank.Sieve.Pinned.Discovery.Packed
