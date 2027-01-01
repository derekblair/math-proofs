import URMHeaderShared
import URMTagTapesRetained

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
open Linker.Allocation.Preorder
open EdgeTape (words)
open EdgeTape.TagClock (Attains NodeCut node_max)
open Returns (Head)
open Sequential.Serial.Ribbon
variable {k : ℕ}

/-- First observe the setup files with independently paused tally and
capture. During the outline scan retain the completed setup except
the moving source. After the handoff retain only the other files.
The bank's own cut already includes both reused heads. -/
def BankCut (obs : ℕ → ℕ → ℕ) (base d N H : ℕ) (w : Head)
    (ds old : List Bool) (es : List (Bus (k+1))) (i : ℕ) : Prop :=
  (∃ a b r x p, NodeCut N r ∧ Motion.Path x p (Motion.fresh (words es).reverse) ∧
    i = obs a b + r + Spindle.cells x) ∨
  (∃ r x p, NodeCut N r ∧ Motion.Path x p ⟨ds,old⟩ ∧
    i = base + Spindle.cells w + Spindle.cells x + r + (words es).length) ∨
  (∃ z, EdgeTape.TagClock.Tapes.Cut d N H w ds old es z ∧ i = base+z)

def bankGrowth (d N H T D E : ℕ) :=
  NodeClock.room N + 5*d + T + D + E + (if H = 0 then 0 else E)

/-- The last cut is an actual maximum. In particular the second
dense copy costs D, since the source is already in A. -/
theorem bank_max (obs : ℕ → ℕ → ℕ) (base d N H T A : ℕ) (w : Head)
    (ds old : List Bool) (es : List (Bus (k+1)))
    (le : ∀ i j, obs i j ≤ A)
    (join : A = base + Spindle.cells w + (ds.length+old.length))
    (last : Attains (EdgeTape.TagClock.Tapes.Cut d N H w ds old es)
      (EdgeTape.TagClock.Tapes.combined d N H T ds.length (words es).length w+old.length)) :
    Attains (BankCut obs base d N H w ds old es)
      (A + bankGrowth d N H T ds.length (words es).length) := by
  have exactSize : A + bankGrowth d N H T ds.length (words es).length =
      base + (EdgeTape.TagClock.Tapes.combined d N H T ds.length (words es).length w+old.length) := by
    unfold bankGrowth EdgeTape.TagClock.Tapes.combined EdgeTape.ReverseBank.total
    omega
  refine ⟨.inr (.inr ⟨_,last.1,exactSize⟩),?_⟩
  intro i cut
  rcases cut with ⟨a,b,r,x,p,node,path,rfl⟩ | ⟨r,x,p,node,path,rfl⟩ | ⟨z,part,rfl⟩
  · have setup := le a b
    have count := (node_max N).2 r node
    have edge := path.grows
    simp only [Motion.fresh,Spindle.cells,List.length_reverse,List.length_nil,add_zero] at edge
    unfold bankGrowth Spindle.cells
    omega
  · have count := (node_max N).2 r node
    have source : Spindle.cells x ≤ ds.length+old.length := path.grows
    unfold bankGrowth
    omega
  · rw [exactSize]
    exact Nat.add_le_add_left (last.2 z part) _

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.bank_max
