import URMFusedSink

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
open Marks Marks.Head
variable {α σ : Type} {f : Marks.Field α} {d : Marks.Head.Device f}

/-- Each live mark starts one item. Its effect takes place before
the next mark is tested. The item restores the caller's live
prefix and returns the free cells for the next item. -/
def consume (k : Sink d σ) : List Bool → List Bool → List Bool → σ → Marks.Head.Trip σ
  | [], r, s, a => ⟨⟨⟨a,s,0⟩,0,0,0⟩,[],r,0⟩
  | false::l, r, s, a => ⟨⟨⟨a,s,0⟩,0,1,1⟩,l,false::r,1⟩
  | true::l, r, s, a =>
    let u := k.run a l (true::r) s
    let z := consume k l u.right u.result.value.rest u.result.value.value
    let v := z.result
    ⟨⟨⟨v.value.value,v.value.rest,u.result.value.reads+v.value.reads⟩,
        u.result.gates+v.gates,u.result.traffic+v.traffic+1,u.result.control+v.control+1⟩,
      z.left,z.right,u.moves+z.moves+1⟩

theorem consume_eq (k : Sink d σ) (l r s : List Bool) (a : σ) :
    consume k l r s a = update (fun xs : List α => xs.foldl k.send a) (Marks.Head.pop d l r s) := by
  induction l generalizing r s a with
  | nil => simp only [consume,Marks.Head.pop,update,replace,List.foldl_nil]
  | cons x l ih =>
    cases x <;> simp only [consume,Marks.Head.pop,Sink.agrees,Marks.Head.Device.restores,ih,
      update,replace,List.foldl_nil,List.foldl_cons]

def collect (k : Sink d σ) (a : σ) (l r s : List Bool) : Marks.Head.Trip σ :=
  let u := Marks.Head.fill s (false::l) r.tail
  let z := consume k u.1.1.value u.2 u.1.1.rest a
  let v := z.result
  ⟨⟨⟨v.value.value,v.value.rest,u.1.1.reads+v.value.reads⟩,
      v.gates,u.1.2+1+v.traffic,u.1.1.reads+v.control⟩,
    z.left,z.right,u.1.2+1+z.moves⟩

theorem collect_eq (k : Sink d σ) (a : σ) (l r s : List Bool) :
    collect k a l r s = update (fun xs : List α => xs.foldl k.send a) (Marks.Head.runList d l r s) := by
  simp only [collect,consume_eq,update,replace,Marks.Head.runList]

/-- Nesting this loop shares the header tape at all depths.
Only the specification mentions a list of item results. -/
def batchSink (k : Sink d σ) : Sink (Marks.Head.nested d) σ where
  send a xs := xs.foldl k.send a
  run := collect k
  agrees := collect_eq k

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.consume_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.collect_eq
