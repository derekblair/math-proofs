import URMTagTapesPeak
import URMTagClockLink

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes
open Dense Linker.Producer Forest.Stream
open Forest.Stream.Returns (Head)
open Sequential.Serial.Ribbon.Spindle.ForkStep.Turn (transfer)

/-- Feed the generated head itself to the bank. The event observation
charges the writes, so no grouped generator or second tag copy is paid. -/
def build (k n m g : ℕ) (w data edges : Head) :
    Output (Packed ((k+1)+(k+1)) m) × ℕ :=
  let r := generate (k+1) w
  let z := transfer data (Motion.fresh [])
  let a := ReverseBank.fold (k+1+k) n m g r.2.1.tags z.dst edges
    (Motion.fresh []) (ReverseBank.saved m g []) 0 0
  (a.bank,work r.2.2+z.work+a.paid+a.bank.gates)

theorem build_eq (k q n m g : ℕ) (w data edges : Head) (fit : q < 2^(k+1))
    (eq : w.live = List.ofFn (digits (k+1) q)) :
    let r := build k n m g w data edges
    TagClock.build k n m g w data edges = (r.1,r.2+savedWork (k+1) q) := by
  obtain ⟨_,_,tags,_,_,_,fee,_,_,_⟩ := checked (Nat.succ_pos k) q fit w eq
  simp only [TagClock.build,build,tags,← fee]
  <;> congr 1 <;> ac_rfl

def link (k t N n m g : ℕ) (w x : Head) (orientation : ℕ) (data : Head) (s : List Bool) :
    (IndexTape.Linked m × ℕ) × ℕ × ℕ :=
  let buf := emptyBuffer ((k+1)+(k+1)) (Selector.addrWidth N (t+1)) n m
  let a := Handoff.sample (t+1) (2*N) (Handoff.boot buf s)
  let r := Handoff.root buf a.1.1.1
  let p := Handoff.seal t r.1
  let z := ReverseBank.render (k := k) (build k n m g w data x) orientation p.1.value
  ((⟨(⟨z.1.value,(p.1.gates+r.1.gates)+z.1.gates⟩,r.2),a.1.1.2,a.1.2,p.2⟩,a.2),g,z.2)

theorem link_eq (k q t N n m g : ℕ) (w x : Head) (orientation : ℕ) (data : Head) (s : List Bool)
    (fit : q < 2^(k+1)) (eq : w.live = List.ofFn (digits (k+1) q)) :
    let z := link k t N n m g w x orientation data s
    TagClock.link k t N n m g w x orientation data s =
      (z.1,z.2.1,z.2.2+savedWork (k+1) q) := by
  simp only [TagClock.link,link,build_eq k q n m g w data x fit eq,ReverseBank.render]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.build
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.build_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.link
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.link_eq
