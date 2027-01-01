import URMPreorderNamed
import URMDirectSetupRun
import URMDirectSourceSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Front
open URMTreewidth Linker Dense CodeGen.Roster
open Returns (Head)

def prepare (t N q : ℕ) (h w : Head) (g : List Bool) : Setup.Result :=
  let r := CodeGen.Emit.Feed.clock w
  let z := Allocation.Preorder.deliver (Allocation.blank (t+1) (Nat.log 2 q+1)) N h g
  ⟨r.made.live,z.1,z.2+r.work⟩

/-- Both halves receive the actual split outputs, including the
free side with the spent unary prefix. The controller can start
without a separate parse of the named tree. -/
def scan (t B N q m : ℕ) (x : InputTape t) (w : Head) (g : List Bool) :=
  let y := Slots.splitInput x.val
  let h := clocks x
  let k := Nat.log 2 q
  let n := Nat.log 2 m+1+B
  let s := Front.prepare t N q y.1.source w g
  let z := Control.idle (t := t) (k := k) m ⟨[false],2⟩
    ⟨y.1.first.live,h.2.1⟩ ⟨y.1.second.live,h.2.2⟩ [] 0
  let ports := Control.writer (t := t) ⟨y.1.param,h.1⟩ n k m
  (Control.Fine.finishRun ports (Control.boot s.clock s.input z),y.2.2+s.work)

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

def extra (t : ℕ) (td : NiceTD V) :=
  Allocation.Preorder.increment t td + (18*(vertexLog V+1)+3)

theorem prepare_named (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (f g : List Bool) :
    let xs := Allocation.namedInput B td a Q D
    let q := Fintype.card V
    Front.prepare t td.nodeCount q ⟨xs,f⟩ (Setup.word q) g =
      ⟨Sequential.Serial.Memory.Frame.marks (vertexLog V+1),Producer.input t B td a Q D,
        Allocation.overheadCost t td+extra t td⟩ := by
  obtain ⟨_,clock,work⟩ := Setup.endpoint (Fintype.card V)
  have d : Nat.log 2 (Fintype.card V) = vertexLog V := rfl
  simp only [Front.prepare,clock,work,d,Allocation.Preorder.deliver_named valid B a Q D,
    extra,add_assoc]

theorem scan_named (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (f g : List Bool) :
    let xs := Allocation.namedInput B td a Q D
    let q := Fintype.card V
    let m := td.introEdges.card
    let x := prefixed t xs f
    let r := Control.dispatch t B td.nodeCount q m x (2*td.nodeCount)
    Front.scan t B td.nodeCount q m x (Setup.word q) g = (r.1,r.2+extra t td) := by
  intro xs q m x r
  let y := Slots.splitInput x.val
  let h := clocks x
  have par : (⟨y.1.param,h.1⟩ : Param (t+1)) = parameter t := by
    apply Subtype.ext
    simp only [y,x,prefixed,Slots.split_eq,Slots.ready,parameter]
  have src : y.1.source = ⟨xs,(KeyBits.tag t []).reverse ++ f⟩ := by
    simp only [y,x,prefixed,Slots.split_eq,Slots.ready]
  have prep := prepare_named valid B a Q D ((KeyBits.tag t []).reverse ++ f) g
  have hprep : Front.prepare t td.nodeCount q y.1.source (Setup.word q) g =
      ⟨Sequential.Serial.Memory.Frame.marks (Nat.log 2 q+1),(slotInput t td.nodeCount q y.1.source.live).1,
        (slotInput t td.nodeCount q y.1.source.live).2+extra t td⟩ := by
    rw [src]
    simp only [xs,q,Control.slotted_named valid B a Q D]
    exact prep
  unfold y at par hprep
  unfold h at par
  apply Prod.ext
  · simp only [Front.scan,hprep,par]
    exact Control.Fine.agrees_named valid B a Q D f
  · simp only [Front.scan,hprep,r,Control.dispatch,add_assoc]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Front
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Front.prepare_named
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Front.scan_named
