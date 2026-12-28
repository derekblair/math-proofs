import URMOperandStep

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape
open Returns Linker Linker.Template Frames Sequential
open TableTape.Tags (scriptCharge linkRows_eq)
variable {b w h n m : ℕ}

def billed (a : Bill) (data : Script b w n m) (buf : Buffer w h n m) : Bill :=
  let previous := accrued a data buf
  {previous with extra := a.extra+spent data buf}

/-- For any caller, the actual waiting tape is restored up to the
free cells. The final operand bill replaces the previous one.
The tag stack, read cursor, assembled pool and other bills agree. -/
theorem march_prefix (data : Script b w n m) (ok : Frames.Fits data)
    (buf : Buffer w h n m) (tail l r : List Bool) (saved : Saved) (a : Bill) (f : List Bool) :
    march b (span data) (.down buf (tape data ++ tail) l r saved a,f) =
      (.up (assemble data buf) tail l (residue data r) saved (billed a data buf),dirt data buf f) := by
  have seed := Marks.nest (seedField w n m) (Marks.action w n m) (fun _ => 2)
    (fun _ => 0) (Marks.action_eq (w := w) (n := n) (m := m))
  have one := Marks.nest (series (seedField w n m)) (Marks.batch (Marks.action w n m))
    actionPrice seedHeaders seed
  have two := Marks.nest (series (series (seedField w n m)))
    (Marks.batch (Marks.batch (Marks.action w n m))) (listPrice actionPrice)
    (listPrice seedHeaders) one
  unfold Marks.Exact at one two
  revert ok buf tail l r saved a f
  induction data with
  | leaf us xs =>
    intro ok buf tail l r saved a f
    rw [span,march_one]
    simp only [tape,List.cons_append,List.nil_append,leaf_step]
    exact congrArg (fun z => (z,f)) (run_prefix (.leaf us xs) ok buf tail l r saved a)
  | one c us xs ih =>
    intro ok buf tail l r saved a f
    have pos := nodes_pos c
    simp only [span,march_add,march_one,tape,List.cons_append,List.append_assoc,
      advanceTape,meteredStep,step,put_pair,ih ok.1,get_pair,route,dispatch,
      Marks.Head.drive_eq,Marks.payloads_eq us ok.2,one,JobTape.gather_eq,assemble,residue,
      billed,accrued,spent,dirt,Bill.fields,Bill.pay,scriptPrice,scriptCharge,headers,nodes,
      List.length_cons,List.length_append]
      <;> congr 1 <;> congr 1 <;> congr 1 <;> omega
  | two x y us xs ix iy =>
    intro ok buf tail l r saved a f
    have px := nodes_pos x
    have py := nodes_pos y
    simp only [span,march_add,march_one,tape,List.cons_append,List.append_assoc,
      advanceTape,meteredStep,step,put_pair,ix ok.1,iy ok.2.1,get_pair,route,List.tail_cons,List.headD,
      storeBlock_eq,restore_block,binary_unpack,Bill.charge,
      Marks.Head.drive_eq,Marks.payloads_eq us ok.2.2,two,JobTape.gather_eq,assemble,residue,
      billed,accrued,spent,dirt,Bill.fields,Bill.pay,scriptPrice,scriptCharge,headers,nodes,
      List.length_cons,List.length_append]
      <;> congr 1 <;> congr 1 <;> congr 1 <;> omega

theorem march_tape (data : Script b w n m) (ok : Frames.Fits data)
    (buf : Buffer w h n m) (tail l r : List Bool) (saved : Saved) (f : List Bool) :
    march b (2*nodes data) (boot buf (tape data ++ tail) l r saved,f) =
      (.done ⟨⟨assemble data buf,tail,(tape data).length⟩,scriptCharge Frames.gates data,
        4*headers data+8*nodes data,
        scriptPrice data+scriptCharge carries data+headers data+2*nodes data⟩
        l (false::false::residue data r.tail.tail) saved (spent data buf),dirt data buf f) := by
  have pos := nodes_pos data
  have ticks := span_eq data
  rw [← ticks,march_add]
  simp only [boot,put_pair,march_prefix data ok,march_one,advanceTape,meteredStep,get_pair,route,dispatch,
    billed,accrued,zero_add]
    <;> congr 1 <;> congr 1 <;> congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.march_prefix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.march_tape
