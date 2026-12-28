import URMStreamReturnStep

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns
open Linker Linker.Template Frames Sequential
open TableTape.Tags (scriptCharge linkRows_eq)
variable {b w h n m : ℕ}

theorem nodes_pos (data : Script b w n m) : 0 < nodes data := by
  cases data <;> simp [nodes]

/-- Count only the tags for edges internal to the subtree. Its
incoming tag is still live when the result is ready. -/
def accrued (a : Bill) (data : Script b w n m) (buf : Buffer w h n m) : Bill :=
  ⟨a.reads+(tape data).length,a.gates+scriptCharge Frames.gates data,
    a.traffic+4*headers data+8*(nodes data-1),
    a.tests+scriptPrice data+scriptCharge carries data+headers data+2*(nodes data-1),
    a.extra+waiting data buf⟩

/-- The machine starts without the tree, even as a stack of pending
calls. Both the control prefix and the waiting left tables survive
the run. Each child returns immediately before its caller's pop. -/
theorem run_prefix (data : Script b w n m) (ok : Frames.Fits data)
    (buf : Buffer w h n m) (tail l r : List Bool) (saved : Saved) (a : Bill) :
    run b (span data) (.down buf (tape data ++ tail) l r saved a) =
      .up (assemble data buf) tail l (residue data r) saved (accrued a data buf) := by
  have seed := Marks.nest (seedField w n m) (Marks.action w n m) (fun _ => 2)
    (fun _ => 0) (Marks.action_eq (w := w) (n := n) (m := m))
  have one := Marks.nest (series (seedField w n m)) (Marks.batch (Marks.action w n m))
    actionPrice seedHeaders seed
  have two := Marks.nest (series (series (seedField w n m)))
    (Marks.batch (Marks.batch (Marks.action w n m))) (listPrice actionPrice)
    (listPrice seedHeaders) one
  unfold Marks.Exact at seed one two
  revert ok buf tail l r saved a
  induction data with
  | leaf us xs =>
    intro ok buf tail l r saved a
    simp only [span,run_one,tape,List.cons_append,List.append_assoc,step,
      Marks.Head.drive_eq,Marks.payloads_eq us ok,seed,linkRows_eq,assemble,residue,
      accrued,waiting,Bill.fields,Bill.pay,scriptPrice,scriptCharge,headers,nodes,
      List.length_cons,List.length_append,actionPrice,seedHeaders]
      <;> congr 1 <;> congr 1 <;> omega
  | one c us xs ih =>
    intro ok buf tail l r saved a
    have pos := nodes_pos c
    simp only [span,run_add,run_one,tape,List.cons_append,List.append_assoc,step,put_pair,
      ih ok.1,get_pair,dispatch,
      Marks.Head.drive_eq,Marks.payloads_eq us ok.2,one,linkRows_eq,assemble,residue,
      accrued,waiting,Bill.fields,Bill.pay,scriptPrice,scriptCharge,headers,nodes,
      List.length_cons,List.length_append]
      <;> congr 1 <;> congr 1 <;> omega
  | two x y us xs ix iy =>
    intro ok buf tail l r saved a
    have px := nodes_pos x
    have py := nodes_pos y
    simp only [span,run_add,run_one,tape,List.cons_append,List.append_assoc,step,put_pair,
      ix ok.1,iy ok.2.1,get_pair,dispatch,List.tail_cons,List.headD,stash,emit_spec,
      reload_eq,binary_unpack,Bill.charge,savePrice,
      Marks.Head.drive_eq,Marks.payloads_eq us ok.2.2,two,
      linkRows_eq,assemble,residue,accrued,waiting,Bill.fields,Bill.pay,
      scriptPrice,scriptCharge,headers,nodes,List.length_cons,List.length_append]
      <;> congr 1 <;> congr 1 <;> omega

def boot (buf : Buffer w h n m) (s l r : List Bool) (saved : Saved) :
    Machine w h n m :=
  let p := putPair false false ⟨l,r⟩
  .down buf s p.live p.free saved ⟨0,0,4,0,0⟩

/-- The extra push and pop are exactly the final stop. The initial
position need not be at the start of a fresh tape. -/
theorem run_tape (data : Script b w n m) (ok : Frames.Fits data)
    (buf : Buffer w h n m) (tail l r : List Bool) (saved : Saved) :
    run b (2*nodes data) (boot buf (tape data ++ tail) l r saved) =
      .done ⟨⟨assemble data buf,tail,(tape data).length⟩,scriptCharge Frames.gates data,
        4*headers data+8*nodes data,
        scriptPrice data+scriptCharge carries data+headers data+2*nodes data⟩
        l (false::false::residue data r.tail.tail) saved (waiting data buf) := by
  have pos := nodes_pos data
  -- The same 2*nodes term occurs in the decision total.
  have ticks := span_eq data
  rw [← ticks,run_add]
  simp only [boot,put_pair,run_prefix data ok,run_one,step,get_pair,dispatch,accrued,zero_add]
    <;> congr 1 <;> congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.nodes_pos
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.run_prefix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.run_tape
