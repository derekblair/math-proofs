import URMTableProbeSplit

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
open KeyBits KeyBits.Canon

structure ProbeResult where
  hit : Bool
  key : List Bool
  rest : List Bool
  held : Tally (List Bool)

/-- The caller saw a one marker. Count its read, write and test.
On a frame, the unary tests and fixed loop together take j tests
including the final width test. Check the query j times, pop its
scratch with m+1 tests and branch on equality. The table pops
are deferred to putBack. -/
def finishRecord (a : Tally (List Bool)) (p : List Bool × ProbeState) : ProbeResult :=
  let z := finishProbe p.2
  let j := p.2.steps+1
  let m := z.2
  ⟨Bool.xor z.1.1 true,z.1.2,p.1,
    ⟨p.2.held,a.gates+(2*m+1),a.traffic+(2*j+4*m),
      a.control+(1+j+j+(m+1)+1)⟩⟩

def probeRecord (b : ℕ) (key xs : List Bool) (a : Tally (List Bool)) : ProbeResult :=
  finishRecord a (probeFrame b xs ⟨key,[],false,true::a.value,0⟩)

/-- Reference state after examining exactly one marked record.
Neither the body list nor its reverse is constructed by the reader. -/
def probeSpec (key body tail : List Bool) (a : Tally (List Bool)) : ProbeResult :=
  let cmp := compareBits key body
  let j := body.length+1
  let m := min key.length body.length
  ⟨cmp.value,key,tail,
    ⟨(true::body).reverse ++ a.value,a.gates+cmp.gates,
      a.traffic+(2*j+4*m),a.control+(2*j+m+3)⟩⟩

theorem probeRecord_eq (b : ℕ) (key xs body tail : List Bool) (a : Tally (List Bool))
    (run : ∀ s, probeFrame b xs s = (tail,body.foldl probeBit s)) :
    probeRecord b key xs a = probeSpec key body tail a := by
  obtain ⟨stack,count⟩ := probe_saved body ⟨key,[],false,true::a.value,0⟩
  have tests (j m : ℕ) : 1+j+j+(m+1)+1 = 2*j+m+3 := by omega
  simp only [probeRecord,finishRecord,run,finish_fold,stack,count,scanQuery_eq,List.reverse_nil,
    List.nil_append,List.length_nil,zero_add,tests,probeSpec,compareBits,different_cost,
    List.reverse_cons,List.append_assoc,List.singleton_append] <;> rfl

theorem probeRecord_key {b : ℕ} (key : List Bool) (v : State b) (tail : List Bool)
    (a : Tally (List Bool)) :
    probeRecord b key (encodeKey v ++ tail) a = probeSpec key (encodeKey v) tail a :=
  probeRecord_eq b key _ _ _ a (probeFrame_key v tail)

/-- The marker alone gives strict progress, even on malformed input. -/
theorem probe_shorter (b : ℕ) (key xs : List Bool) (a : Tally (List Bool)) :
    (probeRecord b key xs a).rest.length < (true::xs).length := by
  obtain ⟨body,tail,eq,run⟩ := probeFrame_split b xs
  rw [probeRecord_eq b key xs body tail a run]
  change tail.length < (true::xs).length
  rw [eq,List.length_cons,List.length_append]
  omega

theorem probe_under (b : ℕ) (key xs : List Bool) (older a : Tally (List Bool)) :
    probeRecord b key xs (under older a) =
      let z := probeRecord b key xs a
      {z with held := under older z.held} := by
  obtain ⟨body,tail,_,run⟩ := probeFrame_split b xs
  rw [probeRecord_eq b key xs body tail (under older a) run,
    probeRecord_eq b key xs body tail a run]
  simp only [probeSpec,under,List.append_assoc,Nat.add_assoc]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.probeRecord_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.probeRecord_key
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.probe_shorter
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.probe_under
