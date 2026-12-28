import URMHandoffCost
import URMAttachFull

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
open Returns Linker
variable {b w h n m : ℕ}

/-- Count a complete output at each node. A join also reads
the recovered left stack and scans the right stack once per group. -/
def extra : Script b w n m → Buffer w h n m → ℕ
  | .leaf us gs, buf => portCost (assemble (.leaf us gs) buf).value.rows
  | .one c us gs, buf =>
    extra c buf + portCost (assemble (.one c us gs) buf).value.rows
  | .two l r us gs, buf =>
    let x := (assemble l buf).value
    extra l buf + extra r x.buf + repackCost x.rows + repeats (argWidth w h n m) gs +
      portCost (assemble (.two l r us gs) buf).value.rows

/-- Keep enough credit for the largest possible later use of the
root as a waiting left table. This credit is spent at most once. -/
theorem balance (data : Script b w n m) (buf : Buffer w h n m) (ok : Attach.Full data buf) :
    extra data buf + 6*IndexTape.extent (assemble data buf).value.rows ≤
      8*JobTape.treeWork data buf + Attach.treeCost data buf := by
  induction data generalizing buf with
  | leaf us gs =>
    have port := (room (assemble (.leaf us gs) buf).value.rows).1
    have e := IndexTape.node_extent buf us (gs.map (startTask h))
    simp only [extra,JobTape.treeWork,JobTape.gather_eq,assemble] at port ⊢
    omega
  | one c us gs ih =>
    have a := ih buf ok.1
    have port := (room (assemble (.one c us gs) buf).value.rows).1
    have e := IndexTape.node_extent (assemble c buf).value.buf us
      (unary (assemble c buf).value.rows gs)
    simp only [extra,JobTape.treeWork,JobTape.gather_eq,assemble,chargeEarlier,
      Attach.treeCost] at port ⊢
    omega
  | two l r us gs il ir =>
    let x := (assemble l buf).value
    let y := (assemble r x.buf).value
    have a := il buf ok.1
    have d := ir x.buf ok.2.1
    have repack := (room x.rows).2
    have loads := repeats_le (x.rows.map Prod.snd) y.rows gs
      (by rw [List.length_map]; exact ok.2.2.1) ok.2.2.2.1
    have port := (room (assemble (.two l r us gs) buf).value.rows).1
    have e := IndexTape.node_extent y.buf us (binary x.rows y.rows gs)
    dsimp only [y,x] at d repack loads e
    simp only [extra,JobTape.treeWork,JobTape.gather_eq,assemble,chargeEarlier,
      binary_unpack,Attach.treeCost,Attach.pairCost] at port ⊢
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.balance
