import URMTagClockAdder
import URMNodeClock

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock
open Forest.Stream.Returns (Head)
open Forest.Stream.Spool.Direct
open Forest.TableTape
open Sequential.Serial.Ribbon.Spindle (cells)
open KeyBits (tag)

def Attains (P : ℕ → Prop) (n : ℕ) : Prop := P n ∧ ∀ i, P i → i ≤ n

/-- A prefix of tally writes, the alternating quotient machine,
a cut during the last turn or a prefix of register loading. -/
def NodeCut (N i : ℕ) : Prop :=
  let x : Head := ⟨tag N [],[]⟩
  let z := Header.convert x [] []
  (∃ h p, Motion.Path h p x ∧ i = cells h) ∨
  (∃ w, Header.Path (.load false ⟨x,⟨[],[]⟩,⟨[],[]⟩,0⟩) w ∧ i = Header.size w.file) ∨
  (∃ p, i = Header.turning (Header.collect x [] []) p) ∨
  (∃ r, Header.NodeClock.Reads ⟨z.spare,[],0⟩ r ∧ i = Header.NodeClock.footprint z r)

theorem node_max (N : ℕ) : Attains (NodeCut N) (Header.NodeClock.room N) := by
  obtain ⟨convert,path,_,eq,_,bound⟩ := Header.NodeClock.checked N
  obtain ⟨_,steps,turn,_⟩ := convert
  constructor
  · exact .inr (.inr (.inr ⟨_,path,eq.symm⟩))
  · intro i h
    rcases h with ⟨u,p,e,rfl⟩ | ⟨w,e,rfl⟩ | ⟨p,rfl⟩ | ⟨r,e,rfl⟩
    · apply e.grows.trans
      unfold Header.NodeClock.room Header.peak
      omega
    · exact ((steps w e).2).trans (Nat.le_add_right _ _)
    · exact (turn p).trans (Nat.le_add_right _ _)
    · exact (bound r e).1

/-- Project one serial addition onto its four actual tape images. -/
def SerialCut (d i : ℕ) : Prop :=
  ∃ (x y : Bus d) (c : Bool),
    let a := CounterTape.supply d x y
    let f := CounterTape.forward a.1 a.2.1 [false] c 0 2
    let e := CounterTape.execute a.1 a.2.1 [] [] c
    ∃ u v r w, AdderCut a.1 u ∧ AdderCut a.2.1 v ∧
      AdderCut f.scratch r ∧ AdderCut e.out w ∧ i = cells u+cells v+cells r+cells w

private def stale (s : List Bool) : Head := ⟨[],s.reverse⟩

private theorem stale_eq (s : List Bool) : cells (stale s) = s.length := by
  simp [cells,stale]

theorem serial_max (d : ℕ) (pos : 0 < d) : Attains (SerialCut d) (6*d+2) := by
  constructor
  · -- Even the empty graph makes the final failed decrement.
    let x := digits d 0
    let y : Bus d := fun _ => true
    let a := CounterTape.supply d x y
    let f := CounterTape.forward a.1 a.2.1 [false] false 0 2
    let e := CounterTape.execute a.1 a.2.1 [] [] false
    have size := ((adder_room d x y false).2 pos).2
    obtain ⟨_,_,_,_,_,_,_,_,_,total,_,_⟩ := size
    refine ⟨x,y,false,stale a.1,stale a.2.1,stale f.scratch,stale e.out,
      ⟨0,.idle _⟩,⟨0,.idle _⟩,⟨0,.idle _⟩,⟨0,.idle _⟩,?_⟩
    rw [stale_eq,stale_eq,stale_eq,stale_eq]
    exact total.symm
  · intro i h
    obtain ⟨x,y,c,u,v,r,w,hu,hv,hr,hw,rfl⟩ := h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,bound⟩ := ((adder_room d x y c).2 pos).2
    exact bound u v r w hu hv hr hw

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.node_max
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.serial_max
