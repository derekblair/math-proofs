import URMStreamTrials

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
open KeyBits.Canon Linker Linker.Template Linker.Producer
variable {b w n m : ℕ}

def optional (n : ℕ) (seed : Wires n m → Seed w n m) (factor : Word m)
    (x : Option (URMForestLift.Reduction.Output.Entry b)) : Block b :=
  match x with
  | none => empty b
  | some y =>
    let r := rawFinish 0 factor y
    send r.1 (seed (loadValue n r.2))

theorem optional_eq (n : ℕ) (seed : Wires n m → Seed w n m) (factor : Word m)
    (x : Option (URMForestLift.Reduction.Output.Entry b)) :
    optional n seed factor x =
      let rs := x.toList.map (rawFinish 0 factor)
      block (seedField w n m) (rs.map Prod.fst) (rs.map fun r => seed (loadValue n r.2)) := by
  cases x with
  | none => rfl
  | some y =>
    let r := rawFinish 0 factor y
    exact send_eq r.1 (seed (loadValue n r.2))

def forgetAt (w n m : ℕ) (x : Fin b) (u : State b) : Tally (Batch b) :=
  let t := dropTrial u.2.2 x
  ⟨⟨optional n (Seed.fixed (w := w)) (1 : Word m) t.value,1⟩,t.gates,0,0⟩

theorem forgetAt_eq (w n m : ℕ) (x : Fin b) (u : State b) :
    forgetAt w n m x u = view (seedField w n m) (dropBatch w n m x u) := by
  simp only [forgetAt,optional_eq,dropBatch] <;> rfl

/-- Always try both decisions. The seed and the coefficient must be
chosen before joining the two writers, even if their keys agree. -/
def edgeAt (n m : ℕ) (e : Bus w) (x y : Fin b) (u : State b) : Tally (Batch b) :=
  let l := edgeTrial u.2.2 x y false
  let r := edgeTrial u.2.2 x y true
  let skip := optional n (Seed.skip e) (1 : Word m) l.value
  let take := optional n (Seed.take e) (-(base m : Word m)) r.value
  ⟨⟨merge skip take,2⟩,l.gates+r.gates,0,0⟩

theorem edgeAt_eq (n m : ℕ) (e : Bus w) (x y : Fin b) (u : State b) :
    edgeAt n m e x y u = view (seedField w n m) (edgeBatch n m e x y u) := by
  simp only [edgeAt,optional_eq,merge_eq,edgeBatch,view,List.map_append]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.optional_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.forgetAt_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.edgeAt_eq
