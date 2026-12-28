import URMDirectPrefix

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control
variable {α : Type}

theorem tag_room (xs s : List Bool) (p : ℕ) :
    let r := saveTag xs s p
    r.out.length + 3*r.rest.length ≤ s.length + 3*xs.length := by
  induction xs generalizing s p with
  | nil => simp [saveTag]
  | cons x xs ih =>
    cases x with
    | false => simp only [saveTag,List.length_cons]; omega
    | true =>
      have sub := ih (true::true::s) (p+7)
      simp only [saveTag,List.length_cons] at sub ⊢
      omega

theorem word_room (c xs s d : List Bool) (p : ℕ) :
    let r := saveWord c xs s d p
    r.1.out.length + 3*r.1.rest.length + r.2.length ≤
      s.length + 3*xs.length + c.length + d.length := by
  induction c generalizing xs s d p with
  | nil => simp [saveWord]
  | cons b c ih =>
    cases xs with
    | nil => simp only [saveWord,List.length_cons]; omega
    | cons x xs =>
      have sub := ih xs (true::x::s) (true::d) (p+12)
      simp only [saveWord,List.length_cons] at sub ⊢
      omega

theorem edge_room (c xs s : List Bool) (p : ℕ) :
    let r := saveEdge c xs s p
    r.1.out.length + 3*r.1.rest.length + r.2.length ≤ s.length + 3*xs.length + c.length + 2 := by
  let x := saveTag xs (false::s) (p+2)
  let y := saveTag x.rest x.out x.cost
  let u := saveWord c y.rest (false::y.out) [] (y.cost+2)
  have e := tag_room xs (false::s) (p+2)
  have h := tag_room x.rest x.out x.cost
  have l := word_room c y.rest (false::y.out) [] (y.cost+2)
  have r := word_room u.2 u.1.rest u.1.out [] u.1.cost
  simp only [saveEdge,u,y,x,List.length_cons,List.length_nil] at e h l r ⊢
  omega

theorem return_room (s d : List Bool) (p : ℕ) :
    (turn false s d p).rest.length ≤ s.length := by
  match s with
  | [] => exact le_rfl
  | false::s => simp [turn]
  | [true] => exact Nat.zero_le _
  | true::x::xs =>
    have h := return_room xs (x::d) (p+7)
    simp only [turn,Bool.false_eq_true,if_false,List.length_cons]
    omega
termination_by s.length

/-- The stack grows at most three cells per consumed input bit.
Include the moving clock. This invariant needs no shape promise. -/
def room (v : Machine α) := v.stack.length + 3*v.input.length + v.clock.length

theorem step_room (f : Ports α) (v : Machine α) : room (step f v) ≤ room v := by
  obtain ⟨pc,xs,s,c,z,p⟩ := v
  cases pc with
  | done | bad => exact le_rfl
  | down =>
    match xs with
    | false::false::_ | false::true::_ =>
      simp only [step,room,List.length_cons]; omega
    | true::false::d::ys =>
      have h := tag_room ys (false::s) (p+11)
      simp only [step,room,List.length_cons] at h ⊢
      omega
    | true::true::ys =>
      have h := edge_room c ys s (p+6)
      simp only [step,room,List.length_cons] at h ⊢
      omega
    | [] | [false] | [true] | [true,false] => exact le_rfl
  | up =>
    match s with
    | false::false::_ | false::true::_ | true::false::_ =>
      simp only [step,room,List.length_cons]; omega
    | true::true::false::ys =>
      let a := turn false ys [] (p+9)
      have h := return_room ys [] (p+9)
      have j := return_room a.rest [] a.cost
      simp only [step,room,a,List.length_cons] at h j ⊢
      omega
    | true::true::true::_::ys =>
      have h := return_room ys [] (p+12)
      simp only [step,room,List.length_cons]
      omega
    | [] | [false] | [true] | [true,true] | [true,true,true] => exact le_rfl

theorem run_room (f : Ports α) (v : Machine α) (i : ℕ) :
    room (run f i v) ≤ room v := by
  induction i generalizing v with
  | zero => exact le_rfl
  | succ i ih => exact (ih (step f v)).trans (step_room f v)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.tag_room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.word_room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.edge_room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.return_room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.step_room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.run_room
