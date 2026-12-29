import URMDirectFrontLink

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Front
open URMTreewidth Dense Linker CodeGen.Roster
open KeyBits (tag tag_length)

/-- Allow independent pauses in the count, prefix, split, bank,
turn and endpoint passes. The scan pause is a grouped boundary. -/
structure Pause where
  tagStep : ℕ
  forkStep : ℕ
  countStep : ℕ
  reverseStep : ℕ
  splitStep : ℕ
  scanStep : ℕ
  turnStep : ℕ
  clockStep : ℕ

def sample (t N q : ℕ) (xs f g : List Bool) (p : Pause) :=
  let v := Source.generate t q xs f
  let s := Slots.splitInput v.1.val
  let d := Nat.log 2 q+1
  Source.sample t q xs f p.tagStep p.forkStep p.countStep p.reverseStep +
    Slots.room (Slots.pause p.splitStep (Slots.start v.1.val)) +
    (Allocation.Preorder.observe (Allocation.blank (t+1) d) N s.1.source g
      p.scanStep p.turnStep + Allocation.Preorder.registers (t+1) d) +
    Setup.clockSpace v.2.1 p.clockStep

theorem sample_le {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
    {G : SimpleGraph V} (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (f g : List Bool) (p : Pause) :
    let xs := Allocation.namedInput B td a Q D
    let q := Fintype.card V
    Front.sample t td.nodeCount q xs f g p ≤
      3*xs.length + 3*f.length + g.length + 7*(t+1) + 15*q + 9 +
        2*Allocation.overheadCost t td + Allocation.Preorder.files (t+1) (vertexLog V+1) td.nodeCount := by
  intro xs q
  let h := f.drop (t+1)
  have first := Source.sample_le t q xs f p.tagStep p.forkStep p.countStep p.reverseStep
  have second := Slots.split_space t xs h p.splitStep
  have third := Allocation.Preorder.observe_named valid B a Q D
    ((tag t []).reverse ++ h) g p.scanStep p.turnStep
  have last := (Setup.clock_peak q).1 p.clockStep
  have w : Nat.log 2 q ≤ q := Nat.log_le_self _ _
  have d : vertexLog V = Nat.log 2 q := rfl
  have small : h.length ≤ f.length := by simp [h]
  simp only [List.length_append,List.length_reverse,tag_length,List.length_nil,d] at third
  simp only [Front.sample,Source.generate_eq,prefixed,Slots.split_eq,Slots.ready,d]
  dsimp only [h,xs,q] at *
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Front
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Front.sample_le
