import URMAllocationStackCost

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp
open URMTreewidth
open Forest.Stream.Returns (Head putBit)
variable {b d : ℕ}

def extent (h : Head) := h.live.length+h.free.length

theorem grows (x : Bool) (h : Head) : extent h ≤ extent (putBit x h) := by
  simp only [extent,putBit,List.length_cons,List.length_tail]
  omega

/-- Pause after j inspections. A hit and an empty bus are terminal. -/
def inspect : ℕ → List Bool → List Bool → Head → Head × Head
  | 0, xs, f, h => (⟨xs,f⟩,h)
  | _+1, [], f, h => (⟨[],f⟩,h)
  | _+1, true::xs, f, h => (⟨xs,true::f⟩,h)
  | j+1, false::xs, f, h => inspect j xs (false::f) (putBit true h)

theorem inspect_bound (xs f : List Bool) (h : Head) (p j : ℕ) :
    let q := inspect j xs f h
    extent q.1 = xs.length+f.length ∧
      extent h ≤ extent q.2 ∧ extent q.2 ≤ extent (probe xs f h p).dest := by
  induction xs generalizing f h p j with
  | nil => cases j <;> exact ⟨rfl,le_rfl,le_rfl⟩
  | cons x xs ih =>
    cases x with
    | true =>
      cases j <;> simp only [inspect,probe,extent,List.length_cons] <;> omega
    | false =>
      cases j with
      | zero =>
        have last := ih (false::f) (putBit true h) (p+6) 0
        exact ⟨rfl,le_rfl,(grows true h).trans last.2.2⟩
      | succ j =>
        obtain ⟨same,left,right⟩ := ih (false::f) (putBit true h) (p+6) j
        refine ⟨?_,(grows true h).trans left,right⟩
        simp only [inspect,List.length_cons] at same ⊢
        omega

/-- Reserve at most one currently inspected bus on top of the output
head. Bank snapshots and the sources of fixed words are external. -/
inductive Fits (b cap : ℕ) : Head → Head → Prop where
  | start (h : Head) (ok : extent h+b ≤ cap) : Fits b cap h h
  | put (h : Head) (x : Bool) (ok : extent (putBit x h)+b ≤ cap) :
      Fits b cap h (putBit x h)
  | slot (h : Head) (a : Bus b)
      (ok : ∀ j, let u := inspect j (List.ofFn a) [] (putBit false h); extent u.1 + extent u.2 ≤ cap) :
      Fits b cap h (stamp a [] h).dest
  | chain {x y z : Head} : Fits b cap x y → Fits b cap y z → Fits b cap x z

def Safe (b : ℕ) (x y : Head) :=
  extent x ≤ extent y ∧ ∀ cap, extent y+b ≤ cap → Fits b cap x y

theorem safe_chain {x y z : Head} (left : Safe b x y) (right : Safe b y z) : Safe b x z :=
  ⟨left.1.trans right.1,fun cap ok => .chain
    (left.2 cap ((Nat.add_le_add_right right.1 b).trans ok)) (right.2 cap ok)⟩

theorem safe_send (b : ℕ) (xs : List Bool) (w : Written) : Safe b w.dest (send xs w).dest := by
  induction xs with
  | nil => exact ⟨le_rfl,fun _ ok => .start _ ok⟩
  | cons x xs ih =>
    exact safe_chain ih ⟨grows x _,fun _ ok => .put _ x ok⟩

theorem safe_address (a : Bus b) (w : Written) : Safe b w.dest (address a w).dest := by
  have cut (j : ℕ) := inspect_bound (List.ofFn a) [] (putBit false w.dest) 2 j
  refine ⟨(grows false w.dest).trans (cut 0).2.2,?_⟩
  intro cap ok
  apply Fits.slot w.dest a
  intro j
  obtain ⟨src,_,dst⟩ := cut j
  change extent (probe (List.ofFn a) [] (putBit false w.dest) 2).dest+b ≤ cap at ok
  simp only [List.length_ofFn,List.length_nil] at src
  change extent (inspect j (List.ofFn a) [] (putBit false w.dest)).1 +
    extent (inspect j (List.ofFn a) [] (putBit false w.dest)).2 ≤ cap
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp.grows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp.inspect_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp.safe_chain
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp.safe_send
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp.safe_address
