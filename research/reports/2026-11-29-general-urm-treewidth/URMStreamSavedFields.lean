import URMStreamFrameNode

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns
open Linker Linker.Template Routing Sequential Selector
variable {w h n m : ℕ}

def argWidth (w h n m : ℕ) := cellBits n m + ((1+w)+(1+h))

def argLayout (w h n m : ℕ) : Layout (Operand w h n m) (argWidth w h n m) :=
  ((cellLayout n m).pair ((flagBit.pair (raw w)).pair (flagBit.pair (raw h)))).via
    (fun x : Operand w h n m => (x.base,(x.useEdge,x.edge),(x.useReg,x.reg)))
    (fun z => ⟨z.1,z.2.1.1,z.2.1.2,z.2.2.1,z.2.2.2⟩) (fun _ => rfl)

def argField (w h n m : ℕ) : Codec (Operand w h n m) where
  write := record (argLayout w h n m)
  read := Sequential.fetch (argLayout w h n m)
  correct x tail := by
    rw [fetch_record]
    simp only [record,List.length_ofFn]

/-- No flag needs to be tested in order to copy the fixed word. -/
def getArg (w h n m : ℕ) (s : List Bool) : Tally (Readout (Operand w h n m)) :=
  ⟨(argField w h n m).read s,0,0,0⟩

theorem getArg_eq (x : Operand w h n m) :
    Marks.Exact (argField w h n m) (getArg w h n m) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) x := by
  intro tail
  simp only [getArg,Codec.correct] <;> rfl

/-- Store only the second projection in row order. The list header
delimits the block even when the left table is empty. -/
def savedBits (xs : Entries w h n m) :=
  (series (argField w h n m)).write (xs.map Prod.snd)

def stash (xs : Entries w h n m) (s : List Bool) := Sequential.emit s (savedBits xs)

def reload (w h n m : ℕ) (s : List Bool) :=
  Marks.Head.drive (Marks.Head.nested (Marks.Head.direct (getArg w h n m)
    (fun _ => rfl))) [] [] s

theorem reload_eq (xs : Entries w h n m) (s : List Bool) :
    reload w h n m (savedBits xs ++ s) =
      ⟨⟨xs.map Prod.snd,s,(savedBits xs).length⟩,0,4*(xs.length+1),2*(xs.length+1)⟩ := by
  have eq := Marks.nest (argField w h n m) (getArg w h n m) (fun _ => 0)
    (fun _ => 0) (getArg_eq (w := w) (h := h) (n := n) (m := m)) (xs.map Prod.snd) s
  simp only [reload,Marks.Head.drive_eq,savedBits,eq,listPrice,Marks.zero_sum,
    List.length_map] <;> congr 1 <;> omega

theorem saved_length (xs : Entries w h n m) :
    (savedBits xs).length = xs.length+1 + xs.length*argWidth w h n m := by
  have len (ys : List (Operand w h n m)) :
      (ys.flatMap (argField w h n m).write).length = ys.length*argWidth w h n m := by
    induction ys with
    | nil => simp
    | cons x ys ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
      simp only [argField,record,List.length_ofFn,add_comm]
  simp only [savedBits,series,KeyBits.tag_length,len,List.length_map]

def unpack (xs : List (Operand w h n m)) : Entries w h n m :=
  xs.map fun x => ([],x)

/-- Joining depends on operand order, never on the old key. -/
theorem attach_unpack (xs : Entries w h n m) (gs : List (List (Linker.Task w h n m))) :
    Linker.attach (unpack (xs.map Prod.snd)) gs = Linker.attach xs gs := by
  induction xs generalizing gs with
  | nil => rfl
  | cons x xs ih =>
    cases gs with
    | nil => rfl
    | cons g gs =>
      change g.map (Linker.Task.times x.2) ++ Linker.attach (unpack (xs.map Prod.snd)) gs =
        g.map (Linker.Task.times x.2) ++ Linker.attach xs gs
      rw [ih]

theorem binary_unpack (xs ys : Entries w h n m) (gs : List (List (List (Seed w n m)))) :
    binary (unpack (xs.map Prod.snd)) ys gs = binary xs ys gs :=
  attach_unpack xs (gs.map (unary ys))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.getArg_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.reload_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.saved_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.attach_unpack
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.binary_unpack
