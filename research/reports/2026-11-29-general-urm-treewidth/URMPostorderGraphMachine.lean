import URMPostorderGraphCollect

/-!
Specialize the packet-to-clock bound to the script produced by the
separator search. Neither a job list, a decomposition, a table
cardinality hypothesis nor an operand order is supplied by the caller.
The steps *between* the column reader and prepared script and the
implementation of scheduled events are still explicit hypotheses.
-/
namespace URMBitRun.Graph
open URMSeparator Trial Script

variable {p w : Nat}

def tree (es : List (Row p w)) :=
  Slots.number names (Build.group names es).2.2

theorem plan_eq (es : List (Row p w)) (tail : Packet.Bits) :
    plan (packet es ++ tail) = some ⟨tail,p,w,_,tree es⟩ := by
  rw [plan,grouped]
  rfl

def width (es : List (Row p w)) := (Build.group names es).2.2.width names

theorem resources (es : List (Row p w)) :
    width es ≤ 4*(Build.treewidth names es+1) ∧
    (emit (tree es) []).length ≤ Slots.budget es.length (width es) := by
  obtain ⟨_,_,_,trim,perm,le⟩ := Build.grouping names es
  have cost := Slots.number_nodes names trim
  rw [perm.length_eq] at cost
  rw [length_emit,List.length_nil,Nat.add_zero]
  exact ⟨le,cost⟩

open Setup
variable {α : Type} {bits : α → Nat} {z : α} {rest : Store α → Option (Store α)}
  {call : Handler (Client α)} {good : Client α → Prop} {act : Word → Client α → Client α}
  {x : Client α} {U L P T j h : Nat}

/-- The time and space bounds cover all prefixes starting at the
raw packet. At the end only the root table remains. The row functions
are parameters, so the result does not assert a matching count. -/
theorem machine (es : List (Row p w)) (tail : Packet.Bits)
    (best : Keyed.Best) (branch : Keyed.Branch (width es) j)
    (decode : Client α → Env (width es) × Table)
    (remaining : Span (prep rest) (Process.used (size bits)) L (ready es tail z) U
      (Packet.start [],start (tree es).nodes (j+(j+h)),x))
    (done : prep rest (Packet.start [],start (tree es).nodes (j+(j+h)),x) = none)
    (service : Service call (size bits) (j+(j+h)) P T good act)
    (hx : good x) (initial : decode x = ((emit (tree es) [],[]),[]))
    (event : ∀ pre u post, rounds (j+(j+h)) (tree es).nodes = pre ++ u::post →
      u.length = j+(j+h) → ∀ y, good y → y = post.foldr act x →
      decode (act u y) = (jobs (Keyed.rules best branch)).event j h (value u) (decode y)) :
    let N := (packet es).length
    let a := j+(j+h)
    let d := (tree es).nodes
    ∃ n y, n ≤ 7*N + U + 4 + d*cycle a + (d*2^a)*T ∧
      Run (run z rest call) (input es tail) n (.solve (start 0 a,y)) ∧
      decode y = (([],[table (Keyed.rules best branch) h (tree es)]),[]) ∧
      ∀ k s, Run (run z rest call) (input es tail) k s → k ≤ n ∧
        Process.space (size bits) s ≤ max (5*N+tail.length+8+bits z) (max L (d+a+2+P)) + 2 := by
  obtain ⟨n,le,trace,peak⟩ := Setup.execute es tail remaining done service hx
  have b := Script.execute _ _ _ (tree es) (Keyed.fits best branch h (tree es)) [] []
  have semantic := Process.tables _ _ b.1 decode initial service hx event
  rw [b.2] at semantic
  exact ⟨n,_,le,trace,semantic,peak⟩

end URMBitRun.Graph

#print axioms URMBitRun.Graph.plan_eq
#print axioms URMBitRun.Graph.resources
#print axioms URMBitRun.Graph.machine
