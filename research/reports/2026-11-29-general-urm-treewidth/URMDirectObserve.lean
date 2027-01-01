import URMDirectSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
open URMTreewidth Linker Linker.Producer CodeGen.Roster CodeGen.Roster.Resident

/-- During either waiting pass retain both the input and parameter
heads. The reader samples use the separate waiting maximum. -/
def observe (t B N q m : ℕ) (xs f : List Bool) (c : Tree (t+1)) (i j k : ℕ) :=
  let x := prefixed t xs f
  let y := Slots.splitInput x.val
  let h := clocks x
  let d := Nat.log 2 q
  let o := readOutline t d N (slotInput t N q y.1.source.live).1
  let z := build ⟨y.1.param,h.1⟩ (Nat.log 2 m+1+B) m o.value ⟨[false],2⟩
    ⟨y.1.first.live,h.2.1⟩ ⟨y.1.second.live,h.2.2⟩ []
  max (snapshot t m xs f (openTree o.value) c i j k z.trail.high)
    (Sequential.Serial.Ribbon.Spindle.cells y.1.source +
      Sequential.Serial.Ribbon.Spindle.cells y.1.param + z.trail.moves)

theorem observe_le (t B N q m : ℕ) (xs f : List Bool) (c : Tree (t+1)) (i j k : ℕ) :
    observe t B N q m xs f c i j k ≤
      xs.length+f.length+reserve (t+1) (total (fun _ => 1) (decoded t N (Nat.log 2 q) xs)) 0 := by
  let x := prefixed t xs f
  let y := Slots.splitInput x.val
  let h := clocks x
  let o := readOutline t (Nat.log 2 q) N (slotInput t N q y.1.source.live).1
  let z := build ⟨y.1.param,h.1⟩ (Nat.log 2 m+1+B) m o.value ⟨[false],2⟩
    ⟨y.1.first.live,h.2.1⟩ ⟨y.1.second.live,h.2.2⟩ []
  have good := z.trail.fits
  rw [List.length_nil,zero_add] at good
  have cut := snapshot_le t m xs f (openTree o.value) c i j k z.trail.high good
  have eq : openTree o.value = decoded t N (Nat.log 2 q) xs := by
    have src : y.1.source.live = xs := by simp only [y,x,prefixed,Slots.split_eq,Slots.ready]
    unfold o
    rw [src] <;> rfl
  have dep := Nat.mul_le_mul_right (residentLimit (t+1) 0) (depth_le (openTree o.value))
  have heads : Sequential.Serial.Ribbon.Spindle.cells y.1.source +
      Sequential.Serial.Ribbon.Spindle.cells y.1.param = xs.length+f.length+2*(t+1) := by
    simp only [y,x,prefixed,Slots.split_eq,Slots.ready,Sequential.Serial.Ribbon.Spindle.cells,
      List.length_append,List.length_reverse,KeyBits.tag_length,List.length_nil]
    omega
  change max (snapshot t m xs f (openTree o.value) c i j k z.trail.high)
    (Sequential.Serial.Ribbon.Spindle.cells y.1.source +
      Sequential.Serial.Ribbon.Spindle.cells y.1.param + z.trail.moves) ≤ _
  rw [reserve,← eq,heads]
  have moves := z.trail.movesFit
  exact max_le (by omega) (by omega)

theorem observe_named {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
    {G : SimpleGraph V} (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (f : List Bool) (c : Tree (t+1)) (i j k : ℕ) :
    let xs := Allocation.namedInput B td a Q D
    observe t B td.nodeCount (Fintype.card V) td.introEdges.card xs f c i j k ≤
      xs.length+f.length+reserve (t+1) td.nodeCount 0 := by
  intro xs
  have h := observe_le t B td.nodeCount (Fintype.card V) td.introEdges.card xs f c i j k
  have count : total (fun _ => 1) (decoded t td.nodeCount (Nat.log 2 (Fintype.card V)) xs) =
      td.nodeCount := decoded_nodes valid B a Q D
  rw [count] at h
  exact h

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.observe_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.observe_named
