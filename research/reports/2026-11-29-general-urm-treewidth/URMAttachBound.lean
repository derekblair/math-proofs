import URMAttachAllowance
import URMJobTree

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
open Returns Linker Linker.Template Selector
variable {b w h n m : ℕ}

theorem outer_le (xs : List (Operand w h n m)) (ys : Entries w h n m)
    (gs : List (List (List (Seed w n m)))) :
    outerCost ys xs gs ≤
      reserve (argWidth w h n m) (series (series (seedField w n m))) gs := by
  let W := argWidth w h n m
  have stop (zs : List (List (List (Seed w n m)))) :
      2 ≤ reserve W (series (series (seedField w n m))) zs :=
    le_trans (by omega) (reserve_floor W _ zs)
  induction xs generalizing gs with
  | nil => cases gs <;> exact stop _
  | cons x xs ih =>
    cases gs with
    | nil => exact stop []
    | cons g gs =>
      rw [outerCost,reserve_cons]
      have a := pass_le ys g
      unfold reserve at a
      have d := ih gs
      omega

/-- The extra coordinate of the traversal has this structural
specification on complete scripts. The buffers occur in the
specification because the operands include register references. -/
def treeCost : Script b w n m → Buffer w h n m → ℕ
  | .leaf _ xs, _ => seedCost xs
  | .one c _ xs, buf =>
    treeCost c buf + singleCost (assemble c buf).value.rows xs
  | .two l r _ xs, buf =>
    let a := (assemble l buf).value
    let z := (assemble r a.buf).value
    treeCost l buf + treeCost r a.buf + pairCost (a.rows.map Prod.snd) z.rows xs

/-- Leave eight units per bit of output available to the parent.
A join spends the right child's reserve once on staging. Its
two opcode bits cover the final tests even for an empty table. -/
theorem tree_balance (data : Script b w n m) (buf : Buffer w h n m) :
    treeCost data buf + 8*IndexTape.extent (assemble data buf).value.rows ≤
      rate (argWidth w h n m) * (tape data).length + 8*JobTape.treeWork data buf := by
  induction data generalizing buf with
  | leaf us xs =>
    have a := seed_le (argWidth w h n m) xs
    have e := IndexTape.node_extent buf us (xs.map (startTask h))
    simp only [treeCost,assemble,JobTape.treeWork,JobTape.gather_eq,reserve,tape,
      List.length_cons,List.length_append,mul_add,mul_one,rate] at a ⊢
    omega
  | one c us xs ih =>
    have d := ih buf
    have a := single_le (assemble c buf).value.rows xs
    have e := IndexTape.node_extent (assemble c buf).value.buf us
      (unary (assemble c buf).value.rows xs)
    simp only [treeCost,assemble,chargeEarlier,JobTape.treeWork,JobTape.gather_eq,
      reserve,tape,List.length_cons,List.length_append,mul_add,mul_one,rate] at a d ⊢
    omega
  | two l r us xs il ir =>
    have dl := il buf
    have dr := ir (assemble l buf).value.buf
    let y := (assemble l buf).value
    let z := (assemble r y.buf).value
    have a := outer_le (y.rows.map Prod.snd) z.rows xs
    have s := stage_le z.rows
    have e := IndexTape.node_extent z.buf us (binary y.rows z.rows xs)
    dsimp only [z,y] at a s e
    simp only [treeCost,pairCost,assemble,chargeEarlier,JobTape.treeWork,
      JobTape.gather_eq,binary_unpack,reserve,tape,List.length_cons,List.length_append,
      mul_add,mul_one,rate] at a dl dr ⊢
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.outer_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.tree_balance
