import URMTagClockInput
import URMReverseBankLink

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock
open Dense Linker.Producer Forest.Stream
open Forest.Stream.Returns (Head)
open Sequential.Serial.Ribbon.Spindle.ForkStep.Turn (transfer)

/-- The guard width is a layout parameter. No vertex count, list of
tags or iteration bound is passed to this routine. -/
def build (k n m g : ℕ) (w data edges : Head) :
    Output (Packed ((k+1)+(k+1)) m) × ℕ :=
  let r := (supply (k+1) w).2
  let z := transfer data (Motion.fresh [])
  let a := ReverseBank.fold (k+1+k) n m g (Motion.fresh r.1) z.dst edges
    (Motion.fresh []) (ReverseBank.saved m g []) 0 0
  (a.bank,r.2+z.work+a.paid+a.bank.gates)

theorem build_eq (k q n m g : ℕ) (w data edges : Head) (fit : q < 2^(k+1))
    (eq : w.live = List.ofFn (digits (k+1) q)) :
    let r := ReverseBank.build (k+1+k) n m g (pairTags (k+1) q).value data edges
    build k n m g w data edges = (r.1,r.2+q*(5*(k+1))+excess (k+1) q (count q)) := by
  simp only [build,supply_eq q fit w eq,ReverseBank.build,send_eq,
    List.append_nil,words_length,tags_length]
  <;> congr 1 <;> ac_rfl

/-- Preserve the previous archive, serializer and gate account.
Only the producer of the tag head changes. -/
def link (k t N n m g : ℕ) (w x : Head) (orientation : ℕ) (data : Head) (s : List Bool) :
    (IndexTape.Linked m × ℕ) × ℕ × ℕ :=
  let buf := emptyBuffer ((k+1)+(k+1)) (Selector.addrWidth N (t+1)) n m
  let a := Handoff.sample (t+1) (2*N) (Handoff.boot buf s)
  let r := Handoff.root buf a.1.1.1
  let p := Handoff.seal t r.1
  let z := ReverseBank.render (k := k) (build k n m g w data x) orientation p.1.value
  ((⟨(⟨z.1.value,(p.1.gates+r.1.gates)+z.1.gates⟩,r.2),a.1.1.2,a.1.2,p.2⟩,a.2),g,z.2)

theorem link_eq (k q t N n m : ℕ) (w x : Head) (orientation : ℕ) (data : Head) (s : List Bool)
    (fit : q < 2^(k+1)) (eq : w.live = List.ofFn (digits (k+1) q)) :
    let z := ReverseBank.link k q t N n m x orientation data s
    link k t N n m (count q-m) w x orientation data s =
      (z.1,z.2.1,z.2.2+excess (k+1) q (count q)) := by
  have cost : (pairTags (k+1) q).gates = q*(5*(k+1)) := by
    simp only [pairTags,count_words (d := k+1) q 0 (by simpa only [zero_add] using fit)]
  simp only [link,ReverseBank.link,tags_length,cost,build_eq k q n m (count q-m) w data x fit eq,
    ReverseBank.render]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.build
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.build_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.link
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.link_eq
