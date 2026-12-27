import URMStreamBlock
import URMForestInsertBatch

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
open KeyBits.Canon Linker Linker.Template Linker.Producer URMChoice
variable {α β : Type} {b w n m : ℕ}

abbrev ResultRow (b m : ℕ) := State b × Value (Word m)

def fixed (w n : ℕ) (r : ResultRow b m) : Block b :=
  send r.1 (Seed.fixed (w := w) (loadValue n r.2))

def specified (w n : ℕ) (xs : Rows (State b) (Word m)) :=
  block (seedField w n m) (xs.map Prod.fst) (fixedSeeds w n xs)

theorem fixed_eq (w n : ℕ) (r : ResultRow b m) :
    fixed w n r = specified w n [r] :=
  send_eq r.1 (Seed.fixed (w := w) (loadValue n r.2))

theorem fixed_cons (w n : ℕ) (r : ResultRow b m) (rs : Rows (State b) (Word m)) :
    merge (fixed w n r) (specified w n rs) = specified w n (r::rs) := by
  rw [fixed_eq]
  unfold specified
  rw [merge_eq] <;> rfl

/-- Consume a trial result exactly where it is produced. A rejected
trial may leave the writers unchanged but always contributes its gates. -/
def trials (f : α → Output β) (step : β → Block b → Block b) : List α → Output (Block b)
  | [] => ⟨empty b,0⟩
  | i::rest =>
    let x := f i
    let t := trials f step rest
    ⟨step x.value t.value,x.gates+t.gates⟩

def writeRow (w n : ℕ) (row : β → ResultRow b m) (y : β) (tail : Block b) :=
  merge (fixed w n (row y)) tail

def acceptedOnly (w n : ℕ) (row : β → ResultRow b m) (y : Option β) (tail : Block b) :=
  match y with
  | none => tail
  | some z => writeRow w n row z tail

theorem trials_map (w n : ℕ) (f : α → Output β) (row : β → ResultRow b m) (xs : List α) :
    trials f (writeRow w n row) xs =
      ⟨specified w n ((xs.map f).map fun x => row x.value),((xs.map f).map Output.gates).sum⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [trials,ih,List.map_cons,List.sum_cons,writeRow,fixed_cons]

theorem trials_filter (w n : ℕ) (f : α → Output (Option β)) (row : β → ResultRow b m)
    (xs : List α) :
    trials f (acceptedOnly w n row) xs =
      ⟨specified w n (((xs.map f).filterMap Output.value).map row),
        ((xs.map f).map Output.gates).sum⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : (f x).value <;>
      simp only [trials,ih,List.map_cons,List.sum_cons,List.filterMap_cons,h,
        acceptedOnly,writeRow,fixed_cons]

def leaf (b w n m : ℕ) : Tally (Batch b) :=
  ⟨⟨fixed w n (m := m) (⟨0,0,initial b⟩,0,1),1⟩,0,0,0⟩

theorem leaf_eq (b w n m : ℕ) :
    leaf b w n m = view (seedField w n m) ⟨startGroup b w n m,0,0,0⟩ := by
  rw [leaf,fixed_eq] <;> rfl

def introduceAt (w n m : ℕ) (x : Fin b) (u : State b) : Tally (Batch b) :=
  let codes := CodeGen.insertList u.2.2
  let t := trials (insertTrial u.2.2 x)
    (writeRow w n (m := m) (fun y => (⟨u.1,u.2.1,y⟩,0,1))) codes.value
  let out := if u.2.2.1 x then empty b else merge (fixed w n (m := m) (u,0,1)) t.value
  ⟨⟨out,introVisits u.2.2⟩,codes.gates+t.gates,codes.traffic,codes.control⟩

theorem introduceAt_eq (w n m : ℕ) (x : Fin b) (u : State b) :
    introduceAt w n m x u = view (seedField w n m) (insertBatch w n m x u) := by
  by_cases h : u.2.2.1 x = true <;>
    simp only [introduceAt,trials_map,h,if_true,if_false,fixed_cons,insertBatch] <;> rfl

def joinAt (w n m : ℕ) (u v : State b) : Tally (Batch b) :=
  let codes := CodeGen.joinList u.2.2 v.2.2
  let t := trials (joinTrial u.2.2 v.2.2)
    (acceptedOnly w n (rawFinish 0 (1 : Word m))) codes.value
  ⟨⟨t.value,joinVisits u.2.2 v.2.2⟩,codes.gates+t.gates,codes.traffic,codes.control⟩

theorem joinAt_eq (w n m : ℕ) (u v : State b) :
    joinAt w n m u v = view (seedField w n m) (joinBatch w n m u v) := by
  simp only [joinAt,trials_filter,joinBatch] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.fixed_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.fixed_cons
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.trials_map
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.trials_filter
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.leaf_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.introduceAt_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.joinAt_eq
