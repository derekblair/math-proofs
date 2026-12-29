import URMDirectFineCapacity

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.Heads
open Linker.Allocation.Preorder
variable {α : Type} {B v : ℕ} (ports : Ports α)

/-- Follow the actual fine states. The three indices at each end
are the controller, the source free side and the five other free
sides. The final index counts physical transfers at two units each. -/
inductive Replay (ports : Ports α) (B v : ℕ) :
    State α → List Bool → File → State α → List Bool → File → ℕ → Prop where
  | stop {s l f} (cap : Fits B v (live s) f) : Replay ports B v s l f s l f 0
  | step {s l f w r g u m h p i j k}
      (cap : Fits B v (live s) f)
      (go : move ports s = (p,w))
      (source : Motion.Path ⟨unread s,l⟩ i ⟨unread w,r⟩)
      (localHeads : Shifts (live s) f (live w) g j)
      (bill : 2*(i+j) + credit w ≤ 2*p + credit s)
      (rest : Replay ports B v w r g u m h k) :
      Replay ports B v s l f u m h (i+j+k)

theorem Replay.ends {s l f u m h p} (run : Replay ports B v s l f u m h p) :
    Fits B v (live u) h ∧ extent (live s) f ≤ extent (live u) h := by
  induction run with
  | stop cap => exact ⟨cap,le_rfl⟩
  | step _ _ _ localHeads _ _ ih => exact ⟨ih.1,localHeads.grows.trans ih.2⟩

/-- The suffix length is subtracted before allocating any scratch.
A read moves its actual bit onto the free side and a push consumes
a cell there first. These free lists persist across all steps. -/
theorem lift_path {s u : State α} {p : ℕ} (path : Path ports s p u)
    (ok : u ≠ .invalid) (l : List Bool) (f : File)
    (cap : Fits B v (live s) f) (room : weight s ≤ B+9*(unread u).length)
    (clock : clocks s ≤ v) :
    ∃ a g j, unread s = a ++ unread u ∧
      Replay ports B v s l f u (a.reverse ++ l) g j ∧
      2*j + credit u ≤ 2*p + credit s := by
  induction path generalizing l f with
  | refl => exact ⟨[],f,0,rfl,.stop cap,le_rfl⟩
  | @cons s w u p q go tail ih =>
    obtain ⟨valid,b,hb,_⟩ := read_path ports tail ok
    have good : (move ports s).2 ≠ .invalid := by rw [go]; exact valid
    have src := read_move ports s good
    have work := paid_move ports s good
    have bounds := weight_move ports s
    simp only [go] at src work bounds
    obtain ⟨a,ha,_,_⟩ := src
    obtain ⟨i,edits,bill⟩ := work
    obtain ⟨g,shift⟩ := edits.shifts f
    have size := bounds.1.trans room
    have ticks := bounds.2.trans clock
    have suffix : (unread u).length ≤ (unread w).length := by
      rw [hb,List.length_append]
      omega
    have next := shift.fits cap (live_fits size ticks suffix)
    obtain ⟨c,h,j,hc,run,paid⟩ := ih ok (a.reverse ++ l) g next size ticks
    have input : Motion.Path ⟨unread s,l⟩ (2*a.length) ⟨unread w,a.reverse ++ l⟩ := by
      rw [ha]
      exact read_bits a _ _
    rw [ha,List.length_append,Nat.add_sub_cancel] at bill
    refine ⟨a ++ c,h,2*a.length+i+j,?_,?_,by omega⟩
    · rw [ha,hc,List.append_assoc]
    · rw [List.reverse_append,List.append_assoc]
      exact .step cap go input shift bill run

open Linker.Producer
variable {t k : ℕ}

/-- Include the two stop writes. The unary clock is supplied.
The returned state contains the same client result as the grouped
fold, even when the transfers for a single issue exceed its fee. -/
def Checked (o : Outline (t+1) k) (xs l : List Bool) (z : α) (retained : ℕ) : Prop :=
  let y := outlineBits o
  let start := State.down (y ++ xs) [false,false] (Sequential.Serial.Memory.Frame.marks (k+1)) z
  let last := State.done xs [] (Sequential.Serial.Memory.Frame.marks (k+1)) (fold ports o z)
  Motion.Path (Motion.fresh []) 4 (Motion.fresh [false,false]) ∧
    ∃ g j, Replay ports (8+9*y.length) (k+1) start l blank last (y.reverse ++ l) g j ∧
      retained = extent (live last) g ∧ 2*retained ≤ 8+9*y.length+4*(k+1) ∧
      4+j ≤ charge o+10 ∧ charge o+10 ≤ 19*y.length

theorem checked (o : Outline (t+1) k) (xs l : List Bool) (z : α) :
    ∃ retained, Checked ports o xs l z retained := by
  let y := outlineBits o
  let start := State.down (y ++ xs) [false,false] (Sequential.Serial.Memory.Frame.marks (k+1)) z
  let last := State.done xs [] (Sequential.Serial.Memory.Frame.marks (k+1)) (fold ports o z)
  have room : weight start ≤ (8+9*y.length)+9*xs.length := by
    simp [weight,start,live,unread,reserveCells] <;> omega
  have ticks : clocks start ≤ k+1 := by simp [clocks,start,live,Sequential.Serial.Memory.Frame.marks]
  have suffix : xs.length ≤ (unread start).length := by
    simp [start,unread]
  have cap := live_fits room ticks suffix
  obtain ⟨a,g,j,ha,run,paid⟩ := lift_path ports (full_path ports o xs z)
    (by intro e; cases e) l blank cap room ticks
  change y ++ xs = a ++ xs at ha
  have eq : a = y := (List.append_cancel_right ha).symm
  subst a
  have limit := (Replay.ends ports run).1.total
  change 2*j+2 ≤ 2*(charge o+6)+2 at paid
  have boot : Motion.Path (Motion.fresh []) 4 (Motion.fresh [false,false]) :=
    .chain (.write false (Motion.fresh [])) (.write false (Motion.fresh [false]))
  exact ⟨extent (live last) g,boot,g,j,run,rfl,limit,by omega,charge_le o⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.Heads
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.Heads.Replay.ends
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.Heads.lift_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.Heads.checked
