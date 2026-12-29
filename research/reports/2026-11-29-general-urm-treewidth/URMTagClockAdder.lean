import URMTagClock

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock
open Forest.TableTape
open Forest.Stream.Returns (Head)
open Forest.Stream.OperandTape (getWord_eq vacate vacate_length)
open Sequential.Serial.Ribbon.Spindle (cells)

private theorem marked_length (xs : List Bool) :
    (CounterTape.track xs []).length = 2*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [CounterTape.track,List.length_cons]
    omega

/-- A cut on one head is allowed anywhere on a path to its
fully spent image, with every popped cell still allocated. -/
def AdderCut (s : List Bool) (h : Head) : Prop :=
  ∃ i, Motion.Path h i ⟨[],s.reverse⟩

theorem adder_cut_le {s : List Bool} {h : Head} (a : AdderCut s h) :
    cells h ≤ s.length := by
  obtain ⟨_,p⟩ := a
  simpa only [cells,List.length_nil,zero_add,List.length_reverse] using p.grows

/-- At the split p ++ t, a reader has spent p, while a writer
has deposited t and can finish by pushing p in reverse order.
The writer may reuse an earlier allocation of the same width. -/
def AdderLane (s : List Bool) : Prop :=
  ∀ p t : List Bool, p ++ t = s →
    Motion.Path ⟨t,p.reverse⟩ (2*t.length) ⟨[],s.reverse⟩ ∧
    ∀ g : List Bool, g.length ≤ p.length →
      Motion.Path ⟨t,g⟩ (2*p.length) (Motion.fresh s) ∧ AdderCut s ⟨t,g⟩

theorem adder_lane (s : List Bool) : AdderLane s := by
  intro p t eq
  constructor
  · obtain ⟨k,r,f⟩ := Motion.pop t.length (t ++ []) p.reverse [] 0
    rw [getWord_eq] at r f
    simp only [List.append_nil,zero_add] at r f
    rw [← eq,List.reverse_append,f]
    exact r
  · intro g fit
    have free : vacate p.reverse g = [] := by
      apply List.length_eq_zero_iff.mp
      rw [vacate_length,List.length_reverse]
      omega
    have w := Motion.push p.reverse t g
    rw [free,List.reverse_reverse,List.length_reverse,eq] at w
    have r := Endpoints.read_path s.reverse
    rw [List.reverse_reverse,List.length_reverse] at r
    exact ⟨w,_,.chain w r⟩

/-- The four tape images are the actual two inputs, reversed
marked sum and plain output of the serial adder. Pauses can
split even a marker and its bit. No synchronization between
these four projections is needed. Width zero bypasses the run.
Carry and the ordered register ports are outside the tape sum. -/
def AdderRoom (d : ℕ) : Prop :=
  ∀ (x y : Bus d) (c : Bool),
    let z := CounterTape.serial d x y c
    (d = 0 → z.2 = 0) ∧
    (0 < d → z = CounterTape.run x y c ∧
      let a := CounterTape.supply d x y
      let f := CounterTape.forward a.1 a.2.1 [false] c 0 2
      let e := CounterTape.execute a.1 a.2.1 [] [] c
      let n := a.1.length+a.2.1.length+f.scratch.length+e.out.length
      f.left = [] ∧ f.right = [] ∧ e.scratch = [] ∧
      (CounterTape.unload f.scratch [] f.extra).out = e.out ∧
      Sequential.pull d e.out = ⟨z.1.value.1,[],d⟩ ∧
      AdderLane a.1 ∧ AdderLane a.2.1 ∧ AdderLane f.scratch ∧ AdderLane e.out ∧
      n = 6*d+2 ∧ 4*n+2*(d+1) = z.2 ∧
      ∀ u v r w, AdderCut a.1 u → AdderCut a.2.1 v →
        AdderCut f.scratch r → AdderCut e.out w →
        cells u+cells v+cells r+cells w ≤ 6*d+2)

theorem adder_room (d : ℕ) : AdderRoom d := by
  unfold AdderRoom
  intro x y c z
  constructor
  · intro h
    simp only [z,CounterTape.serial_eq]
    exact congrArg CounterTape.extraCost h
  intro pos
  have fee : CounterTape.extraCost d = 26*d+10 := by
    cases d with
    | zero => omega
    | succ k => rfl
  refine ⟨by simp only [z,CounterTape.serial_eq,CounterTape.run_eq,fee],?_⟩
  intro a f e n
  have h := CounterTape.forward_eq x y c [] [] [] [] 0 2
  simp only [List.append_nil,CounterTape.track] at h
  have size : n = 6*d+2 := by
    simp only [n,f,e,a,CounterTape.supply_eq,h,CounterTape.empty_tails,
      marked_length,List.length_reverse,List.length_ofFn]
    omega
  refine ⟨?_,?_,?_,rfl,?_,adder_lane _,adder_lane _,adder_lane _,adder_lane _,size,?_,?_⟩
  · simp only [f,a,CounterTape.supply_eq,h]
  · simp only [f,a,CounterTape.supply_eq,h]
  · simp only [e,a,CounterTape.supply_eq,CounterTape.empty_tails]
  · simp only [e,a,z,CounterTape.supply_eq,CounterTape.empty_tails,
      CounterTape.serial_eq,CounterTape.read_sum]
  · simp only [z,CounterTape.serial_eq,fee,size]
    omega
  · intro u v r w i j k l
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (adder_cut_le i)
      (adder_cut_le j)) (adder_cut_le k)) (adder_cut_le l)).trans size.le

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.adder_cut_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.adder_lane
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.adder_room
