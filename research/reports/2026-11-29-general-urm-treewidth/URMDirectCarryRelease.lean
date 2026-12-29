import URMDirectCarryTree
import URMDirectInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry
open Linker.Producer CodeGen.Roster
variable {b k : ℕ}

/-- Return the archive on the emptied plain head. Count the five
idle tapes at every marker and retain the exact outgoing free lists. -/
def releaseTo (a : Archive) (f : FreeSides) (cap : ℕ) :=
  ∃ src dst, leg .plain ⟨a.bits,f.archive⟩ ⟨[],f.plain⟩ a.cost (release a []) src dst
    (f.pile.length+f.rows.length+f.keys.length+f.items.length+f.acts.length) cap

theorem final_leg {a : Archive} {xs : List Bool} (added : Adds ⟨[false],2⟩ xs a)
    (f : FreeSides) (seed : ℕ) (ok : Funded seed a f) :
    a.cost+a.bits.length ≤ (release a []).cost ∧ releaseTo a f ((release a []).cost+seed) := by
  obtain ⟨i,u,v,eq,_,_,_⟩ := release_room a xs added f.archive f.plain
  have clear := (release_spec a xs [] added).2.1
  rw [clear] at eq
  have bits : a.bits = cells xs.reverse [false] := added.1
  constructor
  · simp only [release,bits,turn_plain,cells_length,List.length_reverse,List.length_cons,
      List.length_nil]
    omega
  refine ⟨u,v,⟨i,eq⟩,?_⟩
  intro j
  have room := (drive_room .plain i ⟨a.bits,f.archive⟩ ⟨[],f.plain⟩ a.cost eq).2 j
  change _ ≤ a.bits.length + f.archive.length + f.plain.length + (release a []).out.length at room
  simp only [Funded,FreeSides.size,release,bits,turn_plain,cells_length,List.length_reverse,
    List.length_append,List.length_cons,List.length_nil] at ok room ⊢
  omega

def throughout (n m : ℕ) (o : Outline b k) (f : FreeSides) (cap : ℕ) :=
  ∃ g high, route n m o ⟨[false],2⟩ f g high ∧ high ≤ cap ∧
    releaseTo (visit n m o ⟨[false],2⟩).archive g cap

theorem through_release (n m : ℕ) (o : Outline b k) (f : FreeSides) :
    throughout n m o f ((generate n m o []).cost+f.size) := by
  let a : Archive := ⟨[false],2⟩
  have start : Funded f.size a f := by simp [Funded,a]
  obtain ⟨g,high,path,ok,le⟩ := (route_paid n m o a).2 f.size f start
  obtain ⟨room,last⟩ := final_leg (visit n m o a).added g f.size ok
  exact ⟨g,high,path,le.trans (Nat.add_le_add_right room _),last⟩

/-- The input decoder uses exactly the outline of production.
The cap uses its actual writer charge, plus the seven seed lengths. -/
def replay (t B N q m : ℕ) (x : InputTape t) (f : FreeSides) :=
  let y := Slots.splitInput x.val
  let o := readOutline t (Nat.log 2 q) N (slotInput t N q y.1.source.live).1
  throughout (Nat.log 2 m+1+B) m o.value f ((run t B N q m x).1.work+f.size)

theorem replay_input (t B N q m : ℕ) (x : InputTape t) (f : FreeSides) :
    Carry.replay t B N q m x f := by
  let y := Slots.splitInput x.val
  let h := clocks x
  let o := readOutline t (Nat.log 2 q) N (slotInput t N q y.1.source.live).1
  let n := Nat.log 2 m+1+B
  have eq := release_eq (b := t+1) ⟨y.1.param,h.1⟩ n m o.value
    ⟨y.1.first.live,h.2.1⟩ ⟨y.1.second.live,h.2.2⟩ []
  have fee : (run t B N q m x).1.work = (generate n m o.value []).cost :=
    congrArg Transfer.cost eq
  change throughout n m o.value f ((run t B N q m x).1.work+f.size)
  rw [fee]
  exact through_release n m o.value f

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.final_leg
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.through_release
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.replay_input
