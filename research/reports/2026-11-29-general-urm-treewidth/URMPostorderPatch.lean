import URMPostorderPlan

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
open URMTreewidth
variable {V : Type} {b w t : ℕ}

abbrev EdgeValue (w : ℕ) := Bool × Bool × BitVec (w+1)

def pinMux (s : Bool) (lo hi : Kind b → Bool) : Block (Kind b → Bool) :=
  ⟨if s then hi else lo,4 * kinds b⟩

/-- The four one-hot patterns depend only on slot names. Charge for
both lower multiplexers even though just one result reaches the
output. The patch flag is constant and the score is wired through. -/
def edgeCommand (w : ℕ) (x y : Fin b) (v : EdgeValue w) : Block (Command b w) :=
  let pins (r a : Bool) :=
    (cmd (b := b) w (.inr (.inr (.inr (.inl (x,y,r,a)))))).1
  let lo := pinMux v.2.1 (pins false false) (pins false true)
  let hi := pinMux v.2.1 (pins true false) (pins true true)
  let out := pinMux v.1 lo.bits hi.bits
  ⟨(out.bits,true,v.2.2),lo.gates + hi.gates + out.gates⟩

theorem edgeCommand_bits (w : ℕ) (x y : Fin b) (r a : Bool) (v : ℤ) :
    (edgeCommand w x y (r,a,(v : BitVec (w+1)))).bits =
      cmd w (.inr (.inr (.inr (.inl (x,y,r,a))))) (some v) := by
  cases r <;> cases a <;> rfl

theorem edgeCommand_fee (w : ℕ) (x y : Fin b) (v : EdgeValue w) :
    (edgeCommand w x y v).gates = 12 * kinds b := by
  simp only [edgeCommand,pinMux]
  omega

def pushCommand (x : Block (Command b w)) (z : Block (List (Command b w))) :
    Block (List (Command b w)) :=
  ⟨x.bits :: z.bits,z.gates+x.gates⟩

def patch (p : Sym2 V → EdgeValue w) : List (Socket V b) → Block (List (Command b w))
  | [] => ⟨[],0⟩
  | .fixed k :: xs => pushCommand ⟨cmd w k,0⟩ (patch p xs)
  | .edge x y e :: xs => pushCommand (edgeCommand w x y (p e)) (patch p xs)

/-- Sequential version for inputs already in reference order.
An edge consumes one record. A missing record signals failure. -/
def patchStream (w : ℕ) : List (Socket V b) → List (EdgeValue w) →
    Option (Block (List (Command b w)) × List (EdgeValue w))
  | [],vs => some (⟨[],0⟩,vs)
  | .fixed k :: xs,vs =>
    (patchStream w xs vs).map fun z => (pushCommand ⟨cmd w k,0⟩ z.1,z.2)
  | .edge _ _ _ :: _,[] => none
  | .edge x y _ :: xs,v :: vs =>
    (patchStream w xs vs).map fun z => (pushCommand (edgeCommand w x y v) z.1,z.2)

theorem patchStream_eq (p : Sym2 V → EdgeValue w) (xs : List (Socket V b))
    (z : List (EdgeValue w)) :
    patchStream w xs ((references xs).map p ++ z) = some (patch p xs,z) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [references,List.map_cons,List.cons_append,patchStream,ih,
      Option.map_some,patch]

theorem patch_gates (p : Sym2 V → EdgeValue w) (xs : List (Socket V b)) :
    (patch p xs).gates = (references xs).length * (12 * kinds b) := by
  induction xs with
  | nil => simp [patch,references]
  | cons x xs ih =>
    cases x <;> simp only [patch,pushCommand,ih,edgeCommand_fee,references,
      List.length_cons,Nat.succ_mul,add_zero]

theorem patch_le (p : Sym2 V → EdgeValue w) (xs : List (Socket V b)) :
    (patch p xs).gates ≤ 12 * (xs.length * cmdBits b w) := by
  rw [patch_gates,mul_left_comm 12]
  exact Nat.mul_le_mul (references_le xs) (Nat.mul_le_mul_left _ (by unfold cmdBits; omega))

variable [DecidableEq V]

def edgeInputs (w : ℕ) (a : Input V) : Sym2 V → EdgeValue w :=
  fun e => (decide (e ∈ a.required),decide (e ∈ a.allowed),(a.weight e : BitVec (w+1)))

theorem patch_bits (w : ℕ) (a : Input V) (xs : List (Socket V b)) :
    (patch (edgeInputs w a) xs).bits = xs.map (attached a w) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [patch,pushCommand,ih,List.map_cons,attached]
    simp only [edgeInputs,edgeCommand_bits]

/-- This cost starts with the sockets and the edge records. The
reference order is independent of both masks and all weights. -/
theorem patch_spec {td : NiceTD V} {G : SimpleGraph V} (w : ℕ) (a : Input V)
    (h : td.SubtreeValid G t) :
    let z := patch (edgeInputs w a) (sockets t td)
    z.bits = commands w (instructions a t td) ∧ z.bits.length = td.nodeCount ∧
      z.gates = td.introEdges.card * (12 * kinds (t+1)) := by
  intro z
  refine ⟨?_,?_,?_⟩
  · unfold z
    rw [patch_bits]
    simpa only [instructions,sockets,List.map_nil,List.append_nil] using
      plan_emit a w td (fun _ => (0 : Fin (t+1))) []
  · simp only [z,patch_bits,List.length_map,sockets_length]
  · unfold z
    rw [patch_gates,(references_exact a h).2.1]

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.edgeCommand_bits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.edgeCommand_fee
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.patchStream_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.patch_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.patch_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.patch_bits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.patch_spec
