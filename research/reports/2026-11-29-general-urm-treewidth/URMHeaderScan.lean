import URMHeaderInput
import URMPreorderVisits
import URMDirectFineExecute

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
open URMTreewidth Dense Linker Linker.Producer CodeGen.Roster
open Returns (Head)

/-- There is no tree-size argument to either pass. Use the last
leaf return to stop the allocator and the bottom return tag to
stop the slotted controller. -/
def scan (t B q m : ℕ) (x : InputTape t) (w : Head) (g : List Bool) :=
  let y := Slots.splitInput x.val
  let h := clocks x
  let k := Nat.log 2 q
  let n := Nat.log 2 m+1+B
  let r := CodeGen.Emit.Feed.clock w
  let s := Allocation.Preorder.supply (Allocation.blank (t+1) (k+1)) y.1.source g
  let z := Control.idle (t := t) (k := k) m ⟨[false],2⟩
    ⟨y.1.first.live,h.2.1⟩ ⟨y.1.second.live,h.2.2⟩ [] 0
  let ports := Control.writer (t := t) ⟨y.1.param,h.1⟩ n k m
  (Control.Fine.finish ports (Control.boot r.made.live s.1 z),y.2.2+(s.2+r.work))

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem supply_named (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (f g : List Bool) :
    Allocation.Preorder.supply (Allocation.blank (t+1) (vertexLog V+1))
        ⟨Allocation.namedInput B td a Q D,f⟩ g =
      (input t B td a Q D,Allocation.overheadCost t td+Allocation.Preorder.increment t td) := by
  let n := Nat.log 2 td.introEdges.card+1+B
  have eq := Allocation.Preorder.supply_eq (Allocation.named td)
    (Allocation.blank (t+1) (vertexLog V+1)) (denseBits n a Q D) f g
  simp only [Allocation.named_nodes] at eq
  exact eq.trans (Allocation.Preorder.deliver_named valid B a Q D f g)

theorem scan_named (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (f g : List Bool) (w : Head)
    (word : w.live = (Setup.word (Fintype.card V)).live) :
    let xs := Allocation.namedInput B td a Q D
    let q := Fintype.card V
    let m := td.introEdges.card
    let x := prefixed t xs f
    let r := Control.dispatch t B td.nodeCount q m x (2*td.nodeCount)
    Header.scan t B q m x w g = (r.1,r.2+Front.extra t td) := by
  intro xs q m x r
  let y := Slots.splitInput x.val
  let h := clocks x
  have par : (⟨y.1.param,h.1⟩ : Param (t+1)) = parameter t := by
    apply Subtype.ext
    simp only [y,x,prefixed,Slots.split_eq,Slots.ready,parameter]
  have src : y.1.source = ⟨xs,(KeyBits.tag t []).reverse ++ f⟩ := by
    simp only [y,x,prefixed,Slots.split_eq,Slots.ready]
  have len : w.live.length = vertexLog V+1 := by
    simp only [word,Setup.word,List.length_ofFn] <;> rfl
  have d : Nat.log 2 q = vertexLog V := rfl
  obtain ⟨_,timer,price⟩ := CodeGen.Emit.Feed.clock_eq w
  rw [len] at timer price
  have out := supply_named valid B a Q D ((KeyBits.tag t []).reverse ++ f) g
  change Allocation.Preorder.supply _ ⟨xs,_⟩ g = _ at out
  rw [← src] at out
  unfold y at par out
  unfold h at par
  refine Eq.trans ?_ (Front.scan_named valid B a Q D f g)
  change Header.scan t B q m x w g = Front.scan t B td.nodeCount q m x (Setup.word q) g
  have prep := Front.prepare_named valid B a Q D ((KeyBits.tag t []).reverse ++ f) g
  change Front.prepare t td.nodeCount q ⟨xs,_⟩ (Setup.word q) g = _ at prep
  rw [← src] at prep
  unfold y at prep
  apply Prod.ext
  · simp only [Header.scan,Front.scan,par,prep,timer,d,out]
    exact Control.Fine.finish_eq _ (root t td) (denseBits (Nat.log 2 m+1+B) a Q D) _
  · simp only [Header.scan,Front.scan,prep,d,out,price,Front.extra,add_assoc]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.supply_named
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.scan_named
