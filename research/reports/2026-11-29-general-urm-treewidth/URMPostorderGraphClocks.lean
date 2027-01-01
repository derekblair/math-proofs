import URMPostorderGraphTape
import URMPostorderGraphRelease
import URMPostorderGraphHalve
import URMPostorderGraphSerial

/-!
Wire the last four setup passes to the same stacks as the reader
and trial controller. The planner leaves a preorder file of the
numbered tree in the script stack. The serial pass turns it into the
reverse script and the unary slot count. The cleanup, count and clock
passes follow. The client carries no tables.
-/
namespace URMBitRun.Graph.Clocks
open Trial Setup Script
variable {α : Type} {p w t : Nat}

inductive Mode where
  | plan | clear | count | form (pc : Width.Mode) | serial (pc : Serial.Mode)
  deriving DecidableEq, Repr

structure Data (α : Type) where
  pc : Mode
  saved : Word := []
  pending : Lookup.Tape := []
  script : Lookup.Tape := []
  park : Lookup.Tape := []
  slots : Nat := 0
  back : Nat := 0
  number : Nat := 0
  spare : Nat := 0
  payload : α
  deriving DecidableEq, Repr

/-- The twelve serial modes still fit in nine bits. -/
def bits (cost : α → Nat) (z : Data α) :=
  9+z.saved.length+2*(z.pending.length+z.script.length+z.park.length)+z.slots+z.back+
    z.number+z.spare+cost z.payload

/-- The halt of the serial pass is the cleanup mode. -/
def promote (pc : Serial.Mode) : Mode :=
  if pc = .over then .clear else .serial pc

/-- Store a serial state in the script, park and pending stacks. -/
def store (z : Data α) (a : Serial.State) : Data α :=
  {z with pc := promote a.pc, script := a.input, park := a.park, pending := a.out, slots := a.slots}

abbrev S (α : Type) := Store (Data α)
abbrev Planner (α : Type) := S α → Option (S α)

/-- Replace the setup's data by the stored serial state. -/
def receive (s : S α) (a : Serial.State) : S α :=
  (s.1,s.2.1,(s.2.2.1,s.2.2.2.1,store s.2.2.2.2 a))

def blank (x : α) : Data α := {pc := .plan, payload := x}

def clearing (b : Nat) (tape : Lookup.Tape) (x : α) (r : Release.State) : S α :=
  (⟨.done,r.input,r.p,r.w,r.r,r.m,r.clock,0,[],[]⟩,Trial.start 0 0,.done,r.data,
    {pc := .clear, saved := r.saved, slots := b, pending := tape, payload := x})

def counting (b : Nat) (saved : Word) (x : α) (r : Count.State) : S α :=
  (Packet.start [],Trial.start r.nodes 0,.done,{},
    {pc := .count, saved := saved, pending := r.pending, script := r.script,
      slots := b, payload := x})

def forming (d : Nat) (saved : Word) (tape : Lookup.Tape) (x : α) (r : Width.State) : S α :=
  (Packet.start [],⟨.offer,d,r.out,0⟩,.done,{},
    ⟨.form r.pc,saved,[],tape,[],r.slots,r.back,r.number,r.spare,x⟩)

def step (make : Planner α) (s : S α) : Option (S α) :=
  let z := s.2.2.2.2
  match z.pc with
  | .plan => make s
  | .clear =>
    let p := s.1
    match Release.step ⟨p.input,z.saved,p.p,p.m,p.w,p.todo,p.clock,s.2.2.2.1⟩ with
    | some r => some (clearing z.slots z.pending z.payload r)
    | none => some (counting z.slots z.saved z.payload ⟨z.pending,[],0⟩)
  | .count =>
    match Count.step ⟨z.pending,z.script,s.2.1.nodes⟩ with
    | some r => some (counting z.slots z.saved z.payload r)
    | none => some (forming s.2.1.nodes z.saved z.script z.payload (Width.start z.slots))
  | .serial pc => (Serial.step ⟨pc,z.script,z.park,z.pending,z.slots⟩).map (receive s)
  | .form pc =>
    (Width.step ⟨pc,z.slots,z.back,z.number,z.spare,s.2.1.bits⟩).map
      (forming s.2.1.nodes z.saved z.script z.payload)

def handoff (es : List (Row p w)) (tail : Word) (d : Code p w t) (x : α) :=
  clearing (t+1) (Tape.file d).reverse x (Release.start es tail)

/-- The planner's output: the restored packet stacks, the preorder
file on the script stack, no slot marks and the client. -/
def placing (r : Release.State) (tape : Lookup.Tape) (x : α) : S α :=
  (⟨.done,r.input,r.p,r.w,r.r,r.m,r.clock,0,[],[]⟩,Trial.start 0 0,.done,r.data,
    store (blank x) ⟨.head,tape,[],[],0⟩)

def serial (es : List (Row p w)) (tail : Word) (d : Code p w t) (x : α) : S α :=
  placing (Release.start es tail) (Serial.preorder d) x

def embed (r : Release.State) (x : α) (a : Serial.State) : S α :=
  (⟨.done,r.input,r.p,r.w,r.r,r.m,r.clock,0,[],[]⟩,Trial.start 0 0,.done,r.data,
    store (blank x) a)

def serial_space (N s C b X : Nat) := 3*N+s+2*C+2*b+X+30

def client (tail : Word) (d : Code p w t) (x : α) : Client (Data α) :=
  (.done,{},⟨.form .done,tail.reverse,[],Tape.file d,[],t+1,0,0,0,x⟩)

def terminal (tail : Word) (d : Code p w t) (x : α) : S α :=
  (Packet.start [],Trial.start d.nodes (Width.total (t+1)),client tail d x)

def time (N s C b : Nat) := 2*N+s+C+Width.time b+2
def space (N s C D b X : Nat) := 3*N+s+2*C+D+b+Width.time b+X+22

theorem stop (make : Planner α) (tail : Word) (d : Code p w t) (x : α) :
    prep (step make) (terminal tail d x) = none := by
  simp [prep,step,terminal,client,Width.step]

/-- The live count of an embedded serial state: the packet stacks, two
trial bits, four client bits, the columns and the serial stacks. -/
theorem live_embed (cost : α → Nat) (r : Release.State) (x : α) (a : Serial.State) :
    Process.used (size (bits cost)) (embed r x a) =
      r.input.length + r.p + r.w + r.r + r.m + r.clock + 4 + 2 + (4 + r.data.bits +
        (9 + 2*(a.out.length + a.input.length + a.park.length) + a.slots + cost x)) := by
  simp only [embed, Process.used, Trial.live, Trial.cells, Trial.start, ones, size, bits, store, blank,
    Packet.cells, List.length_replicate, List.length_nil]
  omega

/-- The serial pass reaches the handoff of the cleanup pass from the
planner's preorder file. No planner, clock or halt premise. The
space counts the restored packet stacks, the columns and the client. -/
theorem produce (make : Planner α) (cost : α → Nat)
    (es : List (Row p w)) (tail : Word) (d : Code p w t) (x : α) :
    let N := (packet es).length
    let C := (Tape.file d).length
    ∃ k, k ≤ Serial.time d ∧
      Span (prep (step make)) (Process.used (size (bits cost)))
        (serial_space N tail.length C (t+1) (cost x))
        (serial es tail d x) k (handoff es tail d x) := by
  intro N C
  let f := prep (step make)
  let live := Process.used (size (bits cost))
  let M := serial_space N tail.length C (t+1) (cost x)
  let r := Release.start es tail
  have budget := Release.budget es tail
  have room : Release.cells r ≤ 3*N+tail.length :=
    budget.2.bound (.nil _) (Nat.zero_le _)
  have cells_eq : Release.cells r =
      r.input.length + r.saved.length + r.p + r.r + r.w + r.m + r.clock + r.data.bits := rfl
  have saved_eq : r.saved.length = 0 := rfl
  have fits (a : Serial.State) (ha : Serial.charge a ≤ 2*(Serial.preorder d).length+6) :
      live (embed r x a) ≤ M := by
    have ge : Serial.cells a ≤ Serial.charge a := by unfold Serial.charge; omega
    rw [Serial.preorder_length] at ha
    show Process.used (size (bits cost)) (embed r x a) ≤ M
    rw [live_embed]
    rw [cells_eq] at room
    unfold Serial.charge Serial.cells at ha ge
    simp only [M, serial_space, N, C]
    omega
  have move (a b : Serial.State) (e : Serial.step a = some b) : f (embed r x a) = some (embed r x b) := by
    have ne : a.pc ≠ .over := by intro h; simp [Serial.step,h] at e
    obtain ⟨pc,input,park,out,slots⟩ := a
    simp only [f,prep,step,embed,promote,ne,ite_false,store,blank]
    rw [e]
    rfl
  have lifted := (Serial.span d).lift (g := f) (space := live) (limit := M) (embed r x)
    (fun a ha => fits a ha) move
  have start : embed r x (Serial.start d) = serial es tail d x := rfl
  have stop : embed r x (Serial.finish d) = handoff es tail d x := by
    simp only [embed,handoff,clearing,store,promote,Serial.finish]
    rfl
  rw [start,stop] at lifted
  exact ⟨Serial.time d,Nat.le_refl _,lifted⟩

/-- No clock, cleanup or machine halt premise. The time and space
include both phase changes, the forward script and the saved suffix. -/
theorem install (make : Planner α) (cost : α → Nat)
    (es : List (Row p w)) (tail : Word) (d : Code p w t) (x : α) :
    let N := (packet es).length
    let C := (Tape.file d).length
    ∃ k, k ≤ time N tail.length C (t+1) ∧
      Span (prep (step make)) (Process.used (size (bits cost)))
        (space N tail.length C d.nodes (t+1) (cost x))
        (handoff es tail d x) k (terminal tail d x) := by
  intro N C
  let f := prep (step make)
  let live := Process.used (size (bits cost))
  let M := space N tail.length C d.nodes (t+1) (cost x)
  obtain ⟨le,r⟩ := Release.budget es tail
  have clear := r.lift (g := f) (space := live) (limit := M)
    (clearing (t+1) (Tape.file d).reverse x) (by
      intro a h
      simp only [live,Process.used,clearing,Packet.cells,Trial.live,Trial.cells,Trial.start,
        ones,size,bits,List.length_reverse,List.length_replicate,List.length_nil,
        M,space,N,C] at *
      unfold Release.cells at h
      omega) (by
      intro a b e
      change (match Release.step a with
        | some r => some (clearing (t+1) (Tape.file d).reverse x r)
        | none => some (counting (t+1) a.saved x ⟨(Tape.file d).reverse,[],0⟩)) = _
      rw [e])
  have count := (Count.script d (Tape.write w)).lift (g := f) (space := live) (limit := M)
    (counting (t+1) tail.reverse x) (by
      intro a h
      simp only [live,Process.used,counting,Packet.cells,Packet.start,Trial.live,Trial.cells,
        Trial.start,ones,size,bits,Columns.bits,List.length_reverse,List.length_replicate,
        List.length_nil,M,space,C,Tape.file,Count.cells] at *
      omega) (by
      intro a b e
      change (match Count.step a with
        | some r => some (counting (t+1) tail.reverse x r)
        | none => some (forming a.nodes tail.reverse a.script x (Width.start (t+1)))) = _
      rw [e])
  obtain ⟨k,hk,v⟩ := Width.generate (t+1)
  have form := v.lift (g := f) (space := live) (limit := M)
    (forming d.nodes tail.reverse (Tape.file d) x) (by
      intro a h
      simp only [live,Process.used,forming,Packet.cells,Packet.start,Trial.live,Trial.cells,
        size,bits,Columns.bits,List.length_reverse,List.length_nil,M,space,C,Width.cells] at *
      omega) (by
      intro a b e
      change (Width.step a).map (forming d.nodes tail.reverse (Tape.file d) x) = _
      rw [e]; rfl)
  have endLe {u v : S α} {n : Nat} (h : Span f live M u n v) : live v ≤ M :=
    h.bound h.run (Nat.le_refl _)
  have last := count.append (.next (endLe count) rfl form)
  refine ⟨_,?_,clear.append (.next (endLe clear) rfl last)⟩
  unfold time N C Tape.file
  omega

end URMBitRun.Graph.Clocks

#print axioms URMBitRun.Graph.Clocks.step
#print axioms URMBitRun.Graph.Clocks.stop
#print axioms URMBitRun.Graph.Clocks.install
#print axioms URMBitRun.Graph.Clocks.live_embed
#print axioms URMBitRun.Graph.Clocks.produce
