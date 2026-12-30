import URMPostorderTemplates

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
open URMChoice
variable {b d w : ℕ}

/-- Shape-only control, independent of the weights and masks. -/
def level : Tree b → ℕ
  | .empty => 0
  | .add _ t | .drop _ t | .edge _ _ _ _ _ t => level t
  | .join l r => if level l = level r then level l + 1 else max (level l) (level r)

theorem level_eq (t : Tree b) :
    Postorder.rank (compile (Polynomial.X : Poly) t) = level t := by
  induction t <;> simp_all only [compile,Postorder.rank,level]

def commands (w : ℕ) : Tree b → List (Command b w)
  | .empty => [cmd w (.inl 0)]
  | .add x t => commands w t ++ [cmd w (.inr (.inl x))]
  | .drop x t => commands w t ++ [cmd w (.inr (.inr (.inl x)))]
  | .edge x y r a v t =>
    commands w t ++ [cmd w (.inr (.inr (.inr (.inl (x,y,r,a))))) (some v)]
  | .join l r =>
    if level r ≤ level l then
      commands w l ++ commands w r ++ [cmd w (.inr (.inr (.inr (.inr false))))]
    else commands w r ++ commands w l ++ [cmd w (.inr (.inr (.inr (.inr true))))]

def expandCode (L : Library b d w) (xs : List (Command b w)) :=
  xs.map fun x => (dispatch L x).bits

theorem commands_eq (e : Book b) (d w : ℕ) (t : Tree b) :
    expandCode (library e d w) (commands w t) = script e d w t := by
  unfold expandCode script code
  induction t with
  | empty =>
    simp only [commands,compile,Postorder.script,List.map_singleton,plain]
    rfl
  | add x t ih | drop x t ih =>
    simp only [commands,compile,Postorder.script,List.map_append,List.map_singleton,ih,plain]
    rfl
  | edge x y r a v t ih =>
    simp only [commands,compile,Postorder.script,List.map_append,List.map_singleton,ih,weighted]
  | join l r hl hr =>
    rw [commands,compile,Postorder.script,level_eq,level_eq]
    split <;> simp only [List.map_append,List.map_singleton,hl,hr,plain] <;> rfl

def cmdBits (b w : ℕ) := kinds b + 1 + (w+1)

/-- Dispatch one command, run the padded node, then release its
image and all local gate outputs before dispatching the next.
The program, library and root address are accounted for separately. -/
def drive (L : Library b d w) (k : Address b) :
    List (Command b w) → Stack b d w → Result b d w
  | [],s => run k [] s
  | x::xs,s =>
    let z := dispatch L x
    let a := issue z.bits (s.take (arity z.bits))
    let c := gather a.bits
    let next := drive L k xs (c.bits :: s.drop (arity z.bits))
    let g := a.gates + c.gates
    let localBits := s.length*Frame b d w + a.bits.length*rowBits b d w + Frame b d w + g
    ⟨next.answer,z.gates+g+next.gates,
      2*cmdBits b w + 2*(arity z.bits+1)*Frame b d w + next.traffic,
      max (localBits + bankBits b d w + z.gates) next.peak⟩

theorem drive_eq (L : Library b d w) (k : Address b) (xs : List (Command b w))
    (s : Stack b d w) :
    let u := run k (expandCode L xs) s
    let v := drive L k xs s
    v.answer = u.answer ∧ v.gates = xs.length * dispatchFee b d w + u.gates ∧
    v.traffic = xs.length * (2*cmdBits b w) + u.traffic ∧
    v.peak ≤ u.peak + bankBits b d w + dispatchFee b d w := by
  induction xs generalizing s with
  | nil =>
    simp only [drive,expandCode,List.map_nil,List.length_nil,zero_mul,zero_add,true_and]
    omega
  | cons x xs ih =>
    let z := (dispatch L x).bits
    let a := issue z (s.take (arity z))
    let t := (gather a.bits).bits :: s.drop (arity z)
    obtain ⟨ans,fee,time,room⟩ := ih t
    simp only [drive,expandCode,List.map_cons,run,dispatch_gates,List.length_cons,Nat.succ_mul xs.length]
    refine ⟨ans,?_,?_,?_⟩ <;> unfold expandCode at * <;> unfold t a z at * <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.level_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.commands_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.drive_eq
