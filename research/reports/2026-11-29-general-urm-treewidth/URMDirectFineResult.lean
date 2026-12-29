import URMDirectFineSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine
open URMTreewidth Linker Linker.Producer Dense
variable {t k : ℕ} {α : Type}

def expand (f : Ports α) (v : Machine α) (i : ℕ) :=
  pause f i (.down v.input v.stack v.clock v.user)

/-- Sample after a sufficient number of transitions. The fuel
is an observation index, not a register of the controller. -/
def finishRun (f : Ports α) (v : Machine α) : Machine α :=
  let y := expand f v (19*v.input.length)
  match y.1 with
  | .done xs s c z => ⟨.done,xs,s,c,z,v.work+y.2⟩
  | _ => {v with pc := .bad}

theorem expand_eq (f : Ports α) (o : Outline (t+1) k) (xs : List Bool) (z : α) :
    finishRun f (boot (Sequential.Serial.Memory.Frame.marks (k+1)) (outlineBits o ++ xs) z) =
      run f (2*total (fun _ => 1) (openTree o)) (boot (Sequential.Serial.Memory.Frame.marks (k+1)) (outlineBits o ++ xs) z) := by
  have bill := charge_le o
  have le : charge o+6 ≤ 19*(outlineBits o ++ xs).length := by
    rw [List.length_append]
    omega
  have last := reached f (full_path f o xs z) (fun i => wait_done f i _ _ _ _) _ le
  rw [run_outline]
  simp only [finishRun,expand,boot,last]
  congr 1 <;> omega

/-- Start at dispatch zero, after the slot translation. The port
parameter is the preserved prefix on a valid named input. -/
def agrees (t B N q m : ℕ) (x : InputTape t) : Prop :=
  let f := writer (parameter t) (Nat.log 2 m+1+B) (Nat.log 2 q) m
  finishRun f (dispatch t B N q m x 0).1 = (dispatch t B N q m x (2*N)).1

theorem agrees_named {V : Type} [LinearOrder V] [Fintype V] {td : NiceTD V} {G : SimpleGraph V}
    (valid : td.RootValid G t) (B : ℕ) (a : Input V) (Q D : Finset (Sym2 V)) (free : List Bool) :
    agrees t B td.nodeCount (Fintype.card V) td.introEdges.card
      (prefixed t (Allocation.namedInput B td a Q D) free) := by
  let m := td.introEdges.card
  let n := Nat.log 2 m+1+B
  let c : Clock (t+1) := ⟨Sequential.Serial.Memory.Frame.marks (t+1),rfl⟩
  have h := expand_eq (writer (parameter t) n (vertexLog V) m) (root t td)
    (denseBits n a Q D) (idle m ⟨[false],2⟩ c c [] 0)
  rw [root_count] at h
  simp only [agrees,body valid B a Q D free]
  exact h

def sample (t B N q m : ℕ) (x : InputTape t) (i : ℕ) :=
  let f := writer (parameter t) (Nat.log 2 m+1+B) (Nat.log 2 q) m
  space (expand f (dispatch t B N q m x 0).1 i).1

theorem sample_le (t B N q m : ℕ) (x : InputTape t) (i : ℕ) :
    sample t B N q m x i ≤ room (dispatch t B N q m x 0).1 := by
  let v := (dispatch t B N q m x 0).1
  let f := writer (parameter t) (Nat.log 2 m+1+B) (Nat.log 2 q) m
  exact pause_space f (.down v.input v.stack v.clock v.user) i

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.expand_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.agrees_named
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.sample_le
