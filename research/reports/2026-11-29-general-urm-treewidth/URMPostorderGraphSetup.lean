import URMPostorderGraphReader
import URMPostorderPacketPass

/-!
A concrete prefix of Process.setup. Reuse the packet reader's data,
p, w, m, todo and spent stacks in place. Its input suffix and stride
are untouched, and all old stacks still count against the peak.
-/
namespace URMBitRun.Graph.Setup

open Process Trial
variable {α : Type} {p w : Nat}

abbrev Client (α : Type) := Reader.Mode × Columns × α
abbrev Store (α : Type) := Process.Setup (Client α)

def seed (z : α) : Client α := (.boot,{},z)

def size (bits : α → Nat) (c : Client α) := 4 + c.2.1.bits + bits c.2.2

def load (s : Store α) : Reader.State :=
  ⟨s.2.2.1,s.1.data,s.1.p,s.1.w,s.1.m,s.1.todo,s.1.spent,s.2.2.2.1⟩

def save (s : Store α) (r : Reader.State) : Store α :=
  ({s.1 with data := r.data, p := r.p, w := r.w, m := r.todo, todo := r.count, spent := r.spare},
    s.2.1,r.pc,r.out,s.2.2.2.2)

def prep (rest : Store α → Option (Store α)) (s : Store α) : Option (Store α) :=
  if s.2.2.1 = .done then rest s else (Reader.step (load s)).map (save s)

def lift (tail : Packet.Bits) (l : Nat) (z : α) (r : Reader.State) : Store α :=
  (⟨.done,tail,r.p,r.w,r.todo,r.count,l,r.spare,[],r.data⟩,start 0 0,r.pc,r.out,z)

/-- At handoff the row count is in the old todo stack. -/
def ready (es : List (Row p w)) (tail : Packet.Bits) (z : α) :=
  lift tail (Packet.stride p w) z (Reader.finish p w es.length (columns es))

def decode (s : Store α) := rows s.1.p s.1.w s.1.todo s.2.2.2.1

theorem decode_ready (es : List (Row p w)) (tail : Packet.Bits) (z : α) :
    rows p w (ready es tail z).1.todo (ready es tail z).2.2.2.1 = es := recover es

variable (bits : α → Nat) (z : α) (rest : Store α → Option (Store α))
  (call : Handler (Client α)) (es : List (Row p w)) (tail : Packet.Bits)

def limit := 3*(packet es).length + tail.length + 8 + bits z

theorem prepare :
    Span (prep rest) (used (size bits)) (limit bits z es tail)
      (enter (seed z) (Packet.finish p w es.length (payload es) tail))
      (Reader.time p w es.length) (ready es tail z) := by
  apply (Reader.budget es).2.lift (lift tail (Packet.stride p w) z)
  · intro r le
    simp only [Reader.cells,Reader.start,Columns.bits,List.length_nil,ite_true] at le
    simp only [used,size,lift,live,cells,start,ones,Packet.cells,Columns.bits,limit,packet,
      Packet.file,Packet.unary,Packet.stride,List.length_append,List.length_replicate,
      List.length_cons,List.length_nil]
    omega
  · intro r t e
    have ne : r.pc ≠ .done := by intro h; simp [Reader.step,h] at e
    change (if r.pc = .done then _ else (Reader.step r).map _) = _
    rw [ite_eq_right ne,e]
    rfl

def input := Phase.input (α := Client α) (Packet.start (packet es ++ tail))

def run := Process.step (seed z) (prep rest) call

def ticks := Packet.time p w es.length + (Reader.time p w es.length + 1)

/-- Through the last record, before any continuation step. No service,
width, graph promise, setup time or table hypothesis. -/
theorem front :
    let N := (packet es).length
    ticks es ≤ 7*N+3 ∧
    Span (run z rest call) (space (size bits)) (5*N+tail.length+10+bits z)
      (input es tail) (ticks es) (.setup (ready es tail z)) := by
  intro N
  have a : Packet.time p w es.length ≤ 4*N :=
    (Packet.budget _ _ _ _ tail (length_payload es)).1
  have b := (Reader.budget es).1
  have pl : (payload es).length ≤ N := by
    simp only [N,packet,Packet.file,List.length_append]; omega
  refine ⟨by unfold ticks; omega,?_⟩
  let K := 5*N+tail.length+10+bits z
  have read := (Packet.read _ _ _ _ tail (length_payload es)).span
    (cap := 5*N+tail.length+7) Packet.step_growth (by
      simp only [Packet.cells,Packet.start,List.length_append,List.length_nil,N,packet] at *
      omega)
  have frame := read.lift (g := run z rest call) (space := space (size bits)) (limit := K)
    Phase.input (by intro r le; simp only [space,K]; omega) (by
      intro r t e
      have ne : r.pc ≠ .done := by intro eq; simp [Packet.step,eq] at e
      simp [run,Process.step,ne,e])
  have body := (prepare bits z rest es tail).lift (g := run z rest call)
    (space := space (size bits)) (limit := K) Phase.setup (by
      intro r le
      change used (size bits) r ≤ 3*N + tail.length + 8 + bits z at le
      simp only [space,K]; omega) (by intro r t e; simp [run,Process.step,e])
  exact frame.append (.next (frame.bound frame.run (Nat.le_refl _)) rfl body)

variable {bits z rest call} {L U d j h P T : Nat} {x : Client α}
  {act : Word → Client α → Client α} {good : Client α → Prop}

/-- Only the continuation after the five-column handoff needs a setup
bound. The service contract and final client agree with Process.execute. -/
theorem execute
    (remaining : Span (prep rest) (used (size bits)) L (ready es tail z) U
      (Packet.start [],start d (j+(j+h)),x))
    (done : prep rest (Packet.start [],start d (j+(j+h)),x) = none)
    (service : Service call (size bits) (j+(j+h)) P T good act) (hx : good x) :
    let N := (packet es).length
    let a := j+(j+h)
    ∃ n, n ≤ 7*N + U + 4 + d*cycle a + (d*2^a)*T ∧
      Run (run z rest call) (input es tail) n (.solve (start 0 a,(rounds a d).foldr act x)) ∧
      ∀ k s, Run (run z rest call) (input es tail) k s → k ≤ n ∧
        space (size bits) s ≤ max (5*N+tail.length+8+bits z) (max L (d+a+2+P)) + 2 := by
  intro N a
  let K := max (limit bits z es tail) L
  have first := (prepare bits z rest es tail).lift (g := prep rest) (limit := K)
    (space := used (size bits)) id (fun _ le => Nat.le_trans le (Nat.le_max_left _ _))
    (fun _ _ e => e)
  have last := remaining.lift (g := prep rest) (limit := K)
    (space := used (size bits)) id (fun _ le => Nat.le_trans le (Nat.le_max_right _ _))
    (fun _ _ e => e)
  obtain ⟨n,le,r,bound⟩ := Process.execute p w es.length _ tail (length_payload es)
    (first.append last) done service hx
  have t := (Reader.budget es).1
  have pl : (payload es).length ≤ N := by
    simp only [N,packet,Packet.file,List.length_append]; omega
  refine ⟨n,?_,r,fun k s hrun => ?_⟩
  · unfold a N packet at *
    omega
  obtain ⟨low,peak⟩ := bound k s hrun
  refine ⟨low, Nat.le_trans peak ?_⟩
  unfold K limit a N packet
  omega

end URMBitRun.Graph.Setup

#print axioms URMBitRun.Graph.Setup.decode_ready
#print axioms URMBitRun.Graph.Setup.prepare
#print axioms URMBitRun.Graph.Setup.front
#print axioms URMBitRun.Graph.Setup.execute
