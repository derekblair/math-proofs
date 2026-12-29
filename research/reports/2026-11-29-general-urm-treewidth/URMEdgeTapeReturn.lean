import URMEdgeTapeProbe

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape
open Forest.Stream.Returns (Head putBit)
open Forest.Stream.OperandTape (vacate vacate_length)
open Sequential.Serial.Ribbon.Spindle (pour turn cells)
open Sequential.Serial.Ribbon.Spindle.ForkStep.Turn (transfer transfer_eq)
variable {w : ℕ}

theorem vacate_empty (s g : List Bool) (fit : g.length ≤ s.length) :
    vacate s g = [] := by
  apply List.length_eq_zero_iff.mp
  rw [vacate_length]
  omega

/-- Track the two free sides, including the exact order in which
the next scan encounters stale cells. -/
theorem pour_eq (s f l g : List Bool) :
    pour s f ⟨l,g⟩ = ⟨⟨[],s.reverse ++ f⟩,⟨s.reverse ++ l,vacate s g⟩,5*s.length+1⟩ := by
  induction s generalizing f l g with
  | nil => rfl
  | cons b s ih =>
    simp only [pour,putBit,ih,List.reverse_cons,List.append_assoc,List.singleton_append,
      vacate,List.length_cons]
    rw [show 5+(5*s.length+1) = 5*(s.length+1)+1 by omega]

theorem reset_eq (s : List Bool) :
    transfer ⟨s,[]⟩ ⟨[],s⟩ = ⟨⟨[],s.reverse⟩,Motion.fresh s.reverse,5*s.length+1⟩ := by
  simp only [transfer_eq,turn,pour_eq,List.append_nil,vacate_empty s s le_rfl,Motion.fresh]

def probe (key : Bus (w+1)) (x y : Head) : Probe :=
  let r := scan w key x y ⟨false,0⟩ 0
  let z := transfer r.scratch r.source
  ⟨z.dst,z.src,r.hit,r.paid+z.work⟩

def perRow {d : ℕ} (es : List (Bus d)) := 10*(words es).length+es.length+2

theorem probe_eq (key : Bus (w+1)) (es : List (Bus (w+1))) (g : List Bool)
    (fit : g.length ≤ (words es).length) :
    let s := words es
    probe key (Motion.fresh s.reverse) ⟨[],g⟩ =
      ⟨Motion.fresh s.reverse,⟨[],s.reverse⟩,Dense.present es key,perRow es⟩ := by
  have empty := vacate_empty (words es).reverse g (by rw [List.length_reverse]; exact fit)
  simp only [probe,scan_eq,empty,reset_eq,perRow]
  rw [show es.length+5*(words es).length+1+(5*(words es).length+1) =
    10*(words es).length+es.length+2 by omega]

/-- Only the marked dense rows are typed. The next query uses the
two heads returned by the previous one, even on a miss. -/
def mark {α : Type} (key : α → Bus (w+1)) :
    List α → Head → Head → Output (List (Bool × α)) × ℕ
  | [], _, _ => (⟨[],0⟩,0)
  | a::xs, x, y =>
    let r := probe (key a) x y
    let t := mark key xs r.source r.scratch
    (⟨(r.hit.value,a)::t.1.value,t.1.gates+r.hit.gates⟩,t.2+r.paid)

theorem mark_eq {α : Type} (key : α → Bus (w+1)) (xs : List α)
    (es : List (Bus (w+1))) (g : List Bool) (fit : g.length ≤ (words es).length) :
    mark key xs (Motion.fresh (words es).reverse) ⟨[],g⟩ =
      (Dense.markRows es key xs,xs.length*perRow es) := by
  induction xs generalizing g with
  | nil => simp [mark,Dense.markRows]
  | cons a xs ih =>
    have nextFit : (words es).reverse.length ≤ (words es).length := by simp only [List.length_reverse,le_refl]
    simp only [mark,probe_eq (key a) es g fit,ih _ nextFit,Dense.markRows,
      List.length_cons,Nat.succ_mul]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.vacate_empty
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.pour_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.reset_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.probe_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.mark_eq
