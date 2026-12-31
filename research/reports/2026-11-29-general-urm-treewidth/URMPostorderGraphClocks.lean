import URMPostorderGraphTape
import URMPostorderGraphRelease
import URMPostorderGraphHalve

/-!
Wire the last three setup passes to the same stacks as the reader
and trial controller. The planner leaves a reverse script, one mark
per slot, the restored packet stacks and a client with no tables.
-/
namespace URMBitRun.Graph.Clocks
open Trial Setup Script
variable {α : Type} {p w t : Nat}

inductive Mode where
  | plan | clear | count | form (pc : Width.Mode)
  deriving DecidableEq, Repr

structure Data (α : Type) where
  pc : Mode
  saved : Word := []
  pending : Lookup.Tape := []
  script : Lookup.Tape := []
  slots : Nat := 0
  back : Nat := 0
  number : Nat := 0
  spare : Nat := 0
  payload : α
  deriving DecidableEq, Repr

/-- Three more modes still fit in nine bits. -/
def bits (cost : α → Nat) (z : Data α) :=
  9+z.saved.length+2*(z.pending.length+z.script.length)+z.slots+z.back+
    z.number+z.spare+cost z.payload

abbrev S (α : Type) := Store (Data α)
abbrev Planner (α : Type) := S α → Option (S α)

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
    ⟨.form r.pc,saved,[],tape,r.slots,r.back,r.number,r.spare,x⟩)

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
  | .form pc =>
    (Width.step ⟨pc,z.slots,z.back,z.number,z.spare,s.2.1.bits⟩).map
      (forming s.2.1.nodes z.saved z.script z.payload)

def handoff (es : List (Row p w)) (tail : Word) (d : Code p w t) (x : α) :=
  clearing (t+1) (Tape.file d).reverse x (Release.start es tail)

def client (tail : Word) (d : Code p w t) (x : α) : Client (Data α) :=
  (.done,{},⟨.form .done,tail.reverse,[],Tape.file d,t+1,0,0,0,x⟩)

def terminal (tail : Word) (d : Code p w t) (x : α) : S α :=
  (Packet.start [],Trial.start d.nodes (Width.total (t+1)),client tail d x)

def time (N s C b : Nat) := 2*N+s+C+Width.time b+2
def space (N s C D b X : Nat) := 3*N+s+2*C+D+b+Width.time b+X+22

theorem stop (make : Planner α) (tail : Word) (d : Code p w t) (x : α) :
    prep (step make) (terminal tail d x) = none := rfl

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
