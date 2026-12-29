import URMTagTriangle

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes
open Forest.Stream.Returns (Head)
variable {d : ℕ}

/-- Bounded evaluator of the transition relation. The bound is an
external observation horizon. Once stopped there are no more events. -/
def drive (d : ℕ) : ℕ → File → File × List Event
  | 0, x => (x,[])
  | n+1, x =>
    if x.pc = .done then (x,[]) else
      let a := advance d x
      let b := drive d n a.1
      (b.1,a.2 ++ b.2)

theorem Steps.drive_eq {x y : File} {es : List Event} {n : ℕ} (p : Steps d x n y es)
    (done : y.pc = .done) (k : ℕ) (fit : n ≤ k) : drive d k x = (y,es) := by
  revert done k
  induction p with
  | idle =>
    intro done k fit
    cases k with
    | zero => rfl
    | succ k => simp only [drive,done,if_true]
  | next active h _ ih =>
    intro done k fit
    cases k with
    | zero => omega
    | succ k => simp only [drive,if_neg active,h,ih done k (by omega)]

def horizon (d : ℕ) := (2^d+1)*(2^d+1)

theorem horizon_le (q : ℕ) (fit : q < 2^d) : count q+2*q+1 ≤ horizon d := by
  have tri (n : ℕ) : count n ≤ n*n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [count,show (n+1)*(n+1) = n*n+2*n+1 by ring]
      omega
  calc
    _ ≤ (q+1)*(q+1) := by rw [show (q+1)*(q+1) = q*q+2*q+1 by ring]; have := tri q; omega
    _ ≤ horizon d := by unfold horizon; exact Nat.mul_le_mul (by omega) (by omega)

def generate (d : ℕ) (w : Head) : Head × File × List Event :=
  let a := load d w
  let b := drive d (horizon d) a.2.1
  (a.1,b.1,a.2.2 ++ b.2)

def savedWork (d q : ℕ) := (d+9)+count q*(20*d+18)+q*(30*d+27)

theorem generate_eq (q : ℕ) (fit : q < 2^d) (w : Head)
    (eq : w.live = List.ofFn (digits d q)) :
    let y := generate d w
    let z := supply d w
    y.1 = z.1 ∧ full d z.2.1 y.2.1 ∧
      Bill y.2.2 (totalWork d q) (5*d+count q*(d+d)) ∧
      ∃ es, Steps d (load d w).2.1 (count q+2*q+1) y.2.1 es ∧
        y.2.2 = (load d w).2.2 ++ es := by
  obtain ⟨l,f⟩ := w
  change l = _ at eq
  subst l
  let xs := List.ofFn (digits d q)
  obtain ⟨a,ha,pa⟩ := load_eq (digits d q) f
  obtain ⟨z,b,run,hz,pb⟩ := triangle_run q fit (digits d 0) [] xs [] []
    (Nat.zero_le _) List.length_ofFn (Nat.zero_le _)
  have stop := run.drive_eq hz.1 (horizon d) (horizon_le q fit)
  have same : (rows (digits d q) (digits d 0) [] 0).1 =
      (rows (digits d q) (digits d 0) [] (3*d)).1 := by
    rw [rows_eq q fit,rows_eq q fit]
  rw [same,TagClock.generate_eq q fit] at hz
  simp only [generate,ha,stop,supply_eq q fit ⟨List.ofFn (digits d q),f⟩ rfl]
  exact ⟨rfl,hz,(pa.join pb).adjust rfl (by simp only [List.length_nil]; omega),b,run,rfl⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.drive
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.Steps.drive_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.horizon_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.generate
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.generate_eq
