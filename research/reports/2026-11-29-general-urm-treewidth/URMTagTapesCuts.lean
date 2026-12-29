import URMTagTapesLink
import URMTagClockPeak

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes
open Forest.Stream.Spool.Direct
open Forest.Stream.Returns (Head)
open Sequential.Serial.Ribbon.Spindle (cells)
variable {d k : ℕ}

/-- The tag head is passed to the bank. Keep all other heads. -/
def retired (d : ℕ) (w : Head) :=
  let y := generate d w
  let z := y.2.1
  cells y.1 + (cells z.remaining + cells z.left + cells z.innerCount +
    cells z.right + cells z.scratch)

theorem retired_eq (q : ℕ) (pos : 0 < d) (fit : q < 2^d) (w : Head)
    (eq : w.live = List.ofFn (digits d q)) : retired d w = cells w+5*d := by
  obtain ⟨_,_,tags,_,_,_,_,endSize,_,_⟩ := checked pos q fit w eq
  have len := (loaded q fit w eq).2.2.2.2.2.1
  unfold size at endSize
  rw [← add_assoc,tags] at endSize
  have t : cells (Motion.fresh (supply d w).2.1) = count q*(d+d) := by
    simp [Motion.fresh,cells,len]
  rw [t] at endSize
  exact Nat.add_right_cancel endSize

/-- During generation, keep the dense input and the captured stream.
During admission, keep the spent input word and all five work heads.
The node cut and the two admission projections may be independent. -/
def Cut (d N H : ℕ) (w : Head) (ds f : List Bool) (es : List (Bus (k+1))) (i : ℕ) : Prop :=
  let y := generate d w
  ∃ r, NodeCut N r ∧
    ((∃ a, Pause w y.2.2 a ∧ i = r+a+ds.length+f.length+(words es).length) ∨
     ∃ a b, ReverseBank.RowPause y.2.1.tags.live.reverse ds f a ∧
       ReverseBank.EdgePause es H b ∧ i = r+retired d w+a+b)

def combined (d N H T D E : ℕ) (w : Head) :=
  Header.NodeClock.room N+(cells w+5*d)+ReverseBank.total T D E H

theorem cut_max (q N : ℕ) (pos : 0 < d) (fit : q < 2^d) (w : Head)
    (eq : w.live = List.ofFn (digits d q)) (ds f : List Bool) (es : List (Bus (k+1))) :
    Attains (Cut d N (count q) w ds f es)
      (combined d N (count q) (count q*(d+d)) ds.length (words es).length w+f.length) := by
  let ts := (generate d w).2.1.tags.live.reverse
  obtain ⟨_,_,tags,_,_,_,_,_,peak,_⟩ := checked pos q fit w eq
  have len : ts.length = count q*(d+d) := by
    unfold ts
    rw [tags,List.length_reverse]
    exact (loaded q fit w eq).2.2.2.2.2.1
  have old := retired_eq q pos fit w eq
  obtain ⟨a,ha⟩ := node_max N
  obtain ⟨b,hb⟩ := row_max ts ds f
  obtain ⟨c,hc⟩ := edge_max es (count q)
  constructor
  · refine ⟨_,a,.inr ⟨_,_,b,c,?_⟩⟩
    unfold combined ReverseBank.total
    omega
  · rintro i ⟨r,h,part⟩
    have u := ha r h
    unfold combined ReverseBank.total
    rcases part with ⟨v,p,rfl⟩ | ⟨v,l,p,t,rfl⟩
    · have := peak.2 v p
      omega
    · have rows := hb v p
      have edges := hc l t
      omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.retired_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.cut_max
