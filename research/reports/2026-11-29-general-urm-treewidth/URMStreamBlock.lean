import URMStreamWriter
import URMTableTagFields

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
open KeyBits KeyBits.Canon Linker Linker.Template Linker.Producer URMChoice
variable {α : Type} {b w n m : ℕ}

/-- A raw stack and two parts of the linker description. All three
are writers. Only the proofs refer to lists of rows and actions. -/
structure Block (b : ℕ) where
  stack : Stack b
  raw : Frame
  actions : Frame
  tagBits : ℕ

def empty (b : ℕ) : Block b := ⟨stacked [],blank,blank,0⟩

def capture (u : State b) (xs : List Bool) (h : xs = encodeKey u) : Stack b :=
  ⟨literal (true::xs),by rw [h]; exact (pushKey u).property⟩

theorem capture_eq (u : State b) (xs : List Bool) (h : xs = encodeKey u) :
    capture u xs h = stacked [u] := by
  subst xs
  exact pushKey_eq u

/-- Share the raw bits between the push and the description.
Charge the two tag loops once, before either writer runs. -/
def send (u : State b) (a : Seed w n m) : Block b :=
  let z := TableTape.Tags.raw u
  ⟨capture u z.value (congrArg TableTape.Raw.Meter.value (TableTape.Tags.raw_eq u)),
    unitFrame (literal z.value),unitFrame (literal ((seedField w n m).write a)),z.tests⟩

def merge (x y : Block b) : Block b :=
  ⟨pushBoth x.stack y.stack,cat x.raw y.raw,cat x.actions y.actions,x.tagBits+y.tagBits⟩

/-- At a child boundary only the actions acquire another level.
In particular an empty frame emits its own stop and a parent mark. -/
def nest (x : Block b) : Block b := {x with actions := unitFrame (closeFrame x.actions)}

def block (p : Codec α) (xs : List (State b)) (ys : List α) : Block b :=
  ⟨stacked xs,frame (payloadField b) (xs.map payload),frame p ys,TableTape.Tags.count xs⟩

theorem send_eq (u : State b) (a : Seed w n m) :
    send u a = block (seedField w n m) [u] [a] := by
  have eq : encodeKey u = (payloadField b).write (payload u) := rfl
  simp only [send,capture_eq,TableTape.Tags.raw_eq,eq,unit_frame,block,
    TableTape.Tags.count,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]

theorem merge_eq (p : Codec α) (xs ys : List (State b)) (leftActs rightActs : List α) :
    merge (block p xs leftActs) (block p ys rightActs) = block p (xs ++ ys) (leftActs ++ rightActs) := by
  simp only [merge,block,pushBoth_eq,frame_append,List.map_append,TableTape.Tags.count_append]

theorem nest_eq (p : Codec α) (xs ys : List (State b)) (leftActs : List α) (rightActs : List (List α)) :
    merge (nest (block p xs leftActs)) (block (series p) ys rightActs) =
      block (series p) (xs ++ ys) (leftActs::rightActs) := by
  simp only [merge,nest,block,pushBoth_eq,frame_append,frame_cons,List.map_append,TableTape.Tags.count_append]

structure Batch (b : ℕ) where
  out : Block b
  visits : ℕ

def view (p : Codec α) (z : Tally (BranchGroup b (List α))) : Tally (Batch b) :=
  ⟨⟨block p z.value.states z.value.actions,z.value.visits⟩,z.gates,z.traffic,z.control⟩

def start (b : ℕ) : Tally (Batch b) := ⟨⟨empty b,0⟩,0,0,0⟩

def group (x y : Tally (Batch b)) : Tally (Batch b) :=
  ⟨⟨merge (nest x.value.out) y.value.out,x.value.visits+y.value.visits⟩,
    x.gates+y.gates,x.traffic+y.traffic,x.control+y.control⟩

theorem fold_view (p : Codec α) (xs : List (State b))
    (f : State b → Tally (BranchGroup b (List α))) :
    xs.foldr (fun u => group (view p (f u))) (start b) =
      view (series p) (batches xs f) := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    rw [List.foldr_cons,ih]
    simp only [group,view,batches,List.map_cons,List.flatMap_cons,List.sum_cons,nest_eq]

/-- Keep the restored bits for a subsequent scan. Only the proof of
their format refers back to the old store. -/
def keepGroups (s : TableTape.Store b) (f : State b → Tally (Batch b)) :
    Tally (Batch b) × TableTape.Store b :=
  let r := TableTape.rewind (fun u => group (f u)) (start b) s.val s.property
  let ok : TableTape.Prefix b r.value.2 := by
    change TableTape.Prefix b (TableTape.rewind (fun u => group (f u)) (start b) s.val s.property).value.2
    rw [TableTape.rewind_tape]
    exact s.property
  (TableTape.extra r.traffic r.control r.value.1,⟨r.value.2,ok⟩)

theorem keepGroups_store (s : TableTape.Store b) (f : State b → Tally (Batch b)) :
    (keepGroups s f).2 = s :=
  Subtype.ext (TableTape.rewind_tape (fun u => group (f u)) (start b) s.val s.property)

def scanGroups (s : TableTape.Store b) (f : State b → Tally (Batch b)) : Tally (Batch b) :=
  (keepGroups s f).1

theorem scanGroups_eq (p : Codec α) (s : TableTape.Store b)
    (f : State b → Tally (BranchGroup b (List α))) :
    scanGroups s (fun u => view p (f u)) = view (series p) (TableTape.readStore s f) := by
  obtain ⟨xs,tail,eq⟩ := s.property
  have a := TableTape.rewind_eq (fun u => group (view p (f u))) (start b) xs tail
    s.val s.property eq
  have d := TableTape.rewind_eq (prependBatch f) (emptyBatch b (List α)) xs tail
    s.val s.property eq
  simp only [scanGroups,keepGroups,TableTape.readStore,a,d,fold_view,fold_batches] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.capture_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.send_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.merge_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.nest_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.fold_view
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.keepGroups_store
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.scanGroups_eq
