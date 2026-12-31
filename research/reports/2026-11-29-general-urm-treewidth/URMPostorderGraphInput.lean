import URMPostorderGraphSetup
import URMPostorderGrouping

/-!
Executable observers. Freeze at the end of demultiplexing. The fuel is
an upper bound for evaluating the trace, not a clock read by a step.
Only the trace up to handoff is charged here. The subsequent grouping
has a bound on separator assignments, not on bit transitions.
-/
namespace URMBitRun.Graph

open URMSeparator Process
variable {p w : Nat}

abbrev Snapshot := Setup.Store Unit

def next := Setup.run () some (fun x => (true,x))

def observe : Nat → Phase (Setup.Client Unit) → Option Snapshot
  | 0, .setup s => if s.2.2.1 = .done then some s else none
  | 0, _ => none
  | k+1, s => (next s).bind (observe k)

def parse (bits : Packet.Bits) :=
  observe (7*bits.length+3) (.input (Packet.start bits))

private theorem freeze {s : Phase (Setup.Client Unit)} {n k : Nat} {z : Snapshot}
    (r : Run next s n (.setup z)) (done : z.2.2.1 = .done) (le : n ≤ k) :
    observe k s = some z := by
  have fixed : next (.setup z) = some (.setup z) := by
    simp [next,Setup.run,Process.step,Setup.prep,done]
  generalize he : Phase.setup z = t at r
  induction r generalizing k with
  | nil =>
    subst_vars
    induction k with
    | zero => simp [observe,done]
    | succ k ih => rw [observe,fixed,Option.bind_some]; exact ih (Nat.zero_le _)
  | next e _ ih =>
    cases k with
    | zero => omega
    | succ k => rw [observe,e,Option.bind_some]; exact ih (by omega) he

theorem parse_packet (es : List (Row p w)) (tail : Packet.Bits) :
    parse (packet es ++ tail) = some (Setup.ready es tail ()) := by
  obtain ⟨time,trace⟩ := Setup.front (fun _ => 0) () some (fun x => (true,x)) es tail
  apply freeze trace.run rfl
  rw [List.length_append]
  omega

/-- A width-independent entry point. Expose the unused suffix and
both dimensions, so no caller supplies a vertex type or score width. -/
structure Result where
  tail : Packet.Bits
  p : Nat
  w : Nat
  trials : Nat
  guess : Nat
  tree : Shape (Row p w)

def group (s : Snapshot) : Result :=
  let a := Build.group names (Setup.decode s)
  ⟨s.1.input,s.1.p,s.1.w,a.1,a.2.1,a.2.2⟩

def fromBits (bits : Packet.Bits) := (parse bits).map group

theorem grouped (es : List (Row p w)) (tail : Packet.Bits) :
    let a := Build.group names es
    fromBits (packet es ++ tail) = some ⟨tail,p,w,a.1,a.2.1,a.2.2⟩ := by
  rw [fromBits,parse_packet,Option.map_some]
  have e : Setup.decode (Setup.ready es tail ()) = es := recover es
  rw [group,e]
  rfl

theorem specification (es : List (Row p w)) (tail : Packet.Bits) :
    let t := Build.treewidth names es
    ∃ (n k : Nat) (q : Shape (Row p w)),
      fromBits (packet es ++ tail) = some ⟨tail,p,w,n,k,q⟩ ∧
      n ≤ (t+1)*(2*es.length * 3^(3*(t+1)+1)) ∧ 1 ≤ k ∧ k ≤ t+1 ∧
      q.Trim ∧ q.rows.Perm es ∧ q.width names ≤ 4*(t+1) :=
  ⟨_,_,_,grouped es tail,Build.grouping names es⟩

end URMBitRun.Graph

#print axioms URMBitRun.Graph.parse_packet
#print axioms URMBitRun.Graph.grouped
#print axioms URMBitRun.Graph.specification
