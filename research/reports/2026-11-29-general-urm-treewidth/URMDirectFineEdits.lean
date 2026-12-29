import URMDirectFineHeads

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.Heads
variable {α : Type} (f : Ports α)

/-- Credit in half units. Popping a saved pair releases two half
units. This pays the difference between the seven-unit pop charge
and the eight units to pop two cells, write one and later clear it. -/
def advance : State α → ℕ
  | .scan (.single _) .. => 4
  | .scan .first .. | .scan .second .. => 2
  | .word .. => 1
  | .done .. => 2
  | _ => 0

def credit (v : State α) :=
  (live v).stack.length + 4*((live v).slots.length+(live v).endpoints.length) + advance v

def Edits (x y : File) (p : ℕ) : Prop :=
  ∃ a b c d e, Edit x.stack y.stack a ∧ Edit x.outClock y.outClock b ∧
    Edit x.backClock y.backClock c ∧ Edit x.slots y.slots d ∧
    Edit x.endpoints y.endpoints e ∧ p = a+b+c+d+e

def Paid (s u : State α) (p : ℕ) : Prop :=
  ∃ j, Edits (live s) (live u) j ∧
    2*(2*((unread s).length-(unread u).length)+j) + credit u ≤ 2*p+credit s

private theorem pay {s u : State α} {p a b c d e : ℕ}
    (hs : Edit (live s).stack (live u).stack a)
    (ho : Edit (live s).outClock (live u).outClock b)
    (hb : Edit (live s).backClock (live u).backClock c)
    (ht : Edit (live s).slots (live u).slots d)
    (hn : Edit (live s).endpoints (live u).endpoints e)
    (le : 2*(2*((unread s).length-(unread u).length)+(a+b+c+d+e)) + credit u ≤ 2*p+credit s) :
    Paid s u p :=
  ⟨_,⟨a,b,c,d,e,hs,ho,hb,ht,hn,rfl⟩,le⟩

private theorem pay_down (xs s c : List Bool) (z : α)
    (ok : (move f (.down xs s c z)).2 ≠ .invalid) :
    Paid (.down xs s c z) (move f (.down xs s c z)).2 (move f (.down xs s c z)).1 := by
  match xs with
  | [] | [false] | [true] | [true,false] => simp [move] at ok
  | false::false::_ =>
    refine pay (keep s) (keep c) (keep []) (keep []) (keep []) ?_
    simp [credit,live,advance,unread,move] <;> omega
  | false::true::_ =>
    refine pay (putOn [false,true] s) (keep c) (keep []) (keep []) (keep []) ?_
    simp [credit,live,advance,unread,move] <;> omega
  | true::false::_::_ | true::true::_ =>
    refine pay (putOn [false] s) (keep c) (keep []) (keep []) (keep []) ?_
    simp [credit,live,advance,unread,move] <;> omega

private theorem pay_up (xs s c : List Bool) (z : α)
    (ok : (move f (.up xs s c z)).2 ≠ .invalid) :
    Paid (.up xs s c z) (move f (.up xs s c z)).2 (move f (.up xs s c z)).1 := by
  match s with
  | [] | [false] | [true] | [true,true] | [true,true,true] => simp [move] at ok
  | false::false::r =>
    refine pay (takeOff [false,false] r) (keep c) (keep []) (keep []) (keep []) ?_
    simp [credit,live,advance,unread,move] <;> omega
  | false::true::r =>
    refine pay (turnJoin r) (keep c) (keep []) (keep []) (keep []) ?_
    simp [credit,live,advance,unread,move] <;> omega
  | true::false::r =>
    refine pay (takeOff [true,false] r) (keep c) (keep []) (keep []) (keep []) ?_
    simp [credit,live,advance,unread,move] <;> omega
  | true::true::false::r =>
    refine pay (takeOff [true,true,false] r) (keep c) (keep []) (keep []) (keep []) ?_
    simp [credit,live,advance,unread,move] <;> omega
  | true::true::true::b::r =>
    refine pay (takeOff [true,true,true,b] r) (keep c) (keep []) (keep []) (keep []) ?_
    simp [credit,live,advance,unread,move] <;> omega

private theorem pay_tag (h : Field) (xs s c : List Bool) (z : α)
    (ok : (move f (.scan h xs s c z)).2 ≠ .invalid) :
    Paid (.scan h xs s c z) (move f (.scan h xs s c z)).2 (move f (.scan h xs s c z)).1 := by
  match xs with
  | [] => simp [move] at ok
  | true::_ =>
    refine pay (putOn [true,true] s) (keep c) (keep []) (keep []) (keep []) ?_
    cases h <;> simp [credit,live,advance,unread,move] <;> omega
  | false::_ =>
    cases h with
    | single b =>
      refine pay (putOn [true,true,true,b,true,false] s) (keep c) (keep []) (keep []) (keep []) ?_
      simp [credit,live,advance,unread,move,nextTag] <;> omega
    | first =>
      refine pay (putOn [true,false] s) (keep c) (keep []) (keep []) (keep []) ?_
      simp [credit,live,advance,unread,move,nextTag] <;> omega
    | second =>
      refine pay (putOn [false,true,false] s) (keep c) (keep []) (keep []) (keep []) ?_
      simp [credit,live,advance,unread,move,nextTag] <;> omega

private theorem pay_word (a : Bool) (xs s c d : List Bool) (z : α)
    (ok : (move f (.word a xs s c d z)).2 ≠ .invalid) :
    Paid (.word a xs s c d z) (move f (.word a xs s c d z)).2 (move f (.word a xs s c d z)).1 := by
  match c, xs with
  | [], _ =>
    cases a with
    | true =>
      refine pay (keep s) (keep []) (keep d) (keep []) (keep []) ?_
      simp [credit,live,advance,unread,move] <;> omega
    | false =>
      refine pay (putOn [true,true,false] s) (keep d) (keep []) (keep []) (keep []) ?_
      simp [credit,live,advance,unread,move] <;> omega
  | _::_, [] => cases a <;> simp [move] at ok
  | b::r, x::_ =>
    cases a with
    | true =>
      refine pay (putOn [true,x] s) (takeOff [b] r) (putOn [true] d) (keep []) (keep []) ?_
      simp [credit,live,advance,unread,move] <;> omega
    | false =>
      refine pay (putOn [true,x] s) (putOn [true] d) (takeOff [b] r) (keep []) (keep []) ?_
      simp [credit,live,advance,unread,move] <;> omega

private theorem pay_pop (h : Need) (xs s c d : List Bool) (z : α)
    (ok : (move f (.pop h xs s c d z)).2 ≠ .invalid) :
    Paid (.pop h xs s c d z) (move f (.pop h xs s c d z)).2 (move f (.pop h xs s c d z)).1 := by
  match s with
  | [] | [true] => simp [move] at ok
  | true::x::r =>
    cases h with
    | single _ =>
      refine pay (takeOff [true,x] r) (keep c) (keep []) (putOn [x] d) (keep []) ?_
      simp [credit,live,advance,unread,move] <;> omega
    | names =>
      refine pay (takeOff [true,x] r) (keep c) (keep []) (keep []) (putOn [x] d) ?_
      simp [credit,live,advance,unread,move] <;> omega
    | slots w =>
      refine pay (takeOff [true,x] r) (keep c) (keep []) (putOn [x] d) (keep w) ?_
      simp [credit,live,advance,unread,move] <;> omega
  | false::r =>
    cases h with
    | single _ =>
      refine pay (takeOff [false] r) (keep c) (keep []) (drain d) (keep []) ?_
      simp [credit,live,advance,unread,move,issue] <;> omega
    | names =>
      refine pay (takeOff [false] r) (keep c) (keep []) (keep []) (keep d) ?_
      simp [credit,live,advance,unread,move,issue] <;> omega
    | slots w =>
      refine pay (takeOff [false] r) (keep c) (keep []) (drain d) (drain w) ?_
      simp [credit,live,advance,unread,move,issue] <;> omega

theorem paid_move (s : State α) (ok : (move f s).2 ≠ .invalid) :
    Paid s (move f s).2 (move f s).1 := by
  cases s with
  | invalid => exact (ok rfl).elim
  | done _ s c _ =>
    refine pay (keep s) (keep c) (keep []) (keep []) (keep []) ?_
    simp [credit,live,advance,unread,move]
  | down .. => exact pay_down f _ _ _ _ ok
  | up .. => exact pay_up f _ _ _ _ ok
  | scan .. => exact pay_tag f _ _ _ _ _ ok
  | word .. => exact pay_word f _ _ _ _ _ _ ok
  | pop .. => exact pay_pop f _ _ _ _ _ _ ok

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.Heads
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.Heads.paid_move
