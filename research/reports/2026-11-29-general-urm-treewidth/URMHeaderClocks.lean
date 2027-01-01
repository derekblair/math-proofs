import URMHeaderInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
open Sequential.Serial.Ribbon
open KeyBits (tag tag_length)
open Returns (Head)
open CodeGen.Roster

/-- Keep the old free side underneath the binary count. The three
other clock heads start empty and each finishes with one cell per
binary digit. -/
theorem clock_peak (q : ℕ) (w : Head) (word : w.live = (Setup.word q).live) :
    let v := Nat.log 2 q+1
    let cap := Spindle.cells w + 3*v
    (∀ i, Setup.clockSpace w i ≤ cap) ∧ Setup.clockSpace w (8*v+3) = cap := by
  have len : w.live.length = Nat.log 2 q+1 := by simp only [word,Setup.word,List.length_ofFn]
  have cap : Sequential.Serial.Ribbon.Spindle.ForkStep.capacity w [] [] [] =
      Spindle.cells w + 3*(Nat.log 2 q+1) := by
    simp only [Sequential.Serial.Ribbon.Spindle.ForkStep.capacity,List.length_nil,len]
    omega
  simpa only [Setup.clockSpace,Sequential.Serial.Ribbon.Spindle.ForkStep.gates,add_zero,len,cap]
    using Sequential.Serial.Ribbon.Spindle.ForkStep.room .one w [] [] []

def kept (q : ℕ) (h u : List Bool) :=
  let v := Nat.log 2 q+1
  max (max h.length (q/2+1)) v + max u.length v + 3*v

theorem kept_le (q : ℕ) (h u : List Bool) :
    kept q h u ≤ h.length+u.length+5*(q+1) := by
  have w := Nat.log_le_self 2 q
  unfold kept
  omega

/-- Retain all three conversion tapes, the pending free cells g,
then the three split outputs and three new endpoint tapes. Count
each reused head once. The two clocks can be taken in either order. -/
def reserved (t q : ℕ) (xs f h u g : List Bool) :=
  Spindle.cells (pack t q xs f).val + g.length + 3*(t+1) + kept q h u

def Clocks (t q : ℕ) (xs f h u g : List Bool) : Prop :=
  let z := convert (pack t q xs f).val h u
  let x := (start (pack t q xs f) h u).1.val
  let a := fun i => Slots.room (Slots.pause i (Slots.start x))
  let b := Setup.clockSpace z.spare
  let cap := reserved t q xs f h u g
  Checked q (tag t xs) f h u ∧ peak q (tag t xs) f h u + g.length ≤ cap ∧
    (∀ i j, a i + b j + Spindle.cells z.saved + g.length ≤ cap) ∧
    Slots.room (Slots.splitInput x).1 + b (8*(Nat.log 2 q+1)+3) +
      Spindle.cells z.saved + g.length = cap

theorem clocks_eq (t q : ℕ) (xs f h u g : List Bool) : Clocks t q xs f h u g := by
  let z := convert (pack t q xs f).val h u
  let x := (start (pack t q xs f) h u).1.val
  obtain ⟨_,_,word,_,_,second,third⟩ := convert_eq q (tag t xs) f h u
  obtain ⟨le,eq⟩ := clock_peak q z.spare word
  have a : Slots.room (Slots.splitInput x).1 = Spindle.cells (pack t q xs f).val + 3*(t+1) := by
    simp only [x,start_eq,prefixed,Slots.split_eq,Slots.ready,Slots.room,Spindle.cells]
    simp only [
      Sequential.Serial.Memory.Frame.marks,List.length_replicate,pack,tag_length,
      List.length_nil,List.length_append,List.length_reverse,spent_length]
    omega
  have b : Spindle.cells z.spare + Spindle.cells z.saved + 3*(Nat.log 2 q+1) = kept q h u := by
    simp only [z,pack,second,third,kept]
  refine ⟨checked q (tag t xs) f h u,?_,?_,?_⟩
  · unfold reserved kept peak pack
    omega
  · intro i j
    have m : Slots.room (Slots.pause i (Slots.start x)) ≤ Slots.room (Slots.splitInput x).1 :=
      Slots.room_le (Slots.start x) i 0 0
    have n := le j
    change Slots.room (Slots.pause i (Slots.start x)) + Setup.clockSpace z.spare j +
      Spindle.cells z.saved + g.length ≤ reserved t q xs f h u g
    unfold reserved
    omega
  · change Slots.room (Slots.splitInput x).1 + Setup.clockSpace z.spare (8*(Nat.log 2 q+1)+3) +
      Spindle.cells z.saved + g.length = reserved t q xs f h u g
    rw [a,eq]
    unfold reserved
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.clock_peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.kept_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.clocks_eq
