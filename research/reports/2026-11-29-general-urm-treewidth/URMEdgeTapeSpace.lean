import URMEdgeTapeReturn

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape
open Forest.Stream.Returns (Head)
open Forest.Stream.OperandTape (getWord getWord_shorter putWord putWord_eq)
open Sequential.Serial.Ribbon.Spindle (cells)
open Sequential.Serial.Ribbon.Spindle.ForkStep (size after)
open Sequential.Serial.Ribbon.Spindle.ForkStep.Turn (entry transfer transfer_eq turn_room)
variable {w : ℕ}

theorem write_path (s : List Bool) (y : Head) :
    Motion.Path y (putWord s y 0).2 (putWord s y 0).1 := by
  obtain ⟨l,g⟩ := y
  rw [putWord_eq,zero_add]
  exact Motion.push s l g

/-- The meter covers the two projected paths, including
overwrites. The terminal source test is always charged. -/
theorem scan_paths (key : Bus (w+1)) (x y : Head) (a : Output Bool) (p : ℕ) :
    let z := scan w key x y a p
    ∃ i j, Motion.Path x i z.source ∧ Motion.Path y j z.scratch ∧ p+i+j+1 ≤ z.paid := by
  rw [scan]
  split
  · exact ⟨0,0,.idle _,.idle _,le_rfl⟩
  · rename_i h
    let r := getWord (w+1) x.live x.free [] 0
    let e := Sequential.pull (w+1) r.bits
    let c := KeyBits.Canon.checkField (inferInstance : LinearOrder (Fin (w+1))) e.value key
    let t := putWord r.bits.reverse y 0
    let a' : Output Bool := ⟨c.value || a.value,a.gates+(c.gates+1)⟩
    let p' := p+1+r.cost+e.reads+t.2
    obtain ⟨i,left,fee⟩ := Motion.pop (w+1) x.live x.free [] 0
    change r.cost = 0+i at fee
    have right : Motion.Path y t.2 t.1 := write_path r.bits.reverse y
    obtain ⟨j,k,u,v,le⟩ := scan_paths key r.pos t.1 a' p'
    refine ⟨i+j,t.2+k,.chain left u,.chain right v,?_⟩
    change p+(i+j)+(t.2+k)+1 ≤ (scan w key r.pos t.1 a' p').paid
    unfold p' at le ⊢
    omega
termination_by x.live.length
decreasing_by
  change (getWord (w+1) x.live x.free [] 0).pos.live.length < x.live.length
  cases eq : x.live with
  | nil => exact (h eq).elim
  | cons b l => exact Nat.lt_succ_of_le (getWord_shorter w l (b::x.free) [b] 2)

/-- Each row starts in this condition. The scratch can be
empty on the first pass and completely stale on the others. -/
def Cuts (es : List (Bus (w+1))) : Prop :=
  let s := words es
  ∀ (key : Bus (w+1)) (g : List Bool), g.length ≤ s.length →
    let x := Motion.fresh s.reverse
    let z := scan w key x ⟨[],g⟩ ⟨false,0⟩ 0
    let r := probe key x ⟨[],g⟩
    r.source = x ∧ r.scratch = ⟨[],s.reverse⟩ ∧ r.hit = Dense.present es key ∧
    r.paid = perRow es ∧ cells z.source+cells z.scratch = 2*s.length ∧
    (∃ i j, Motion.Path x i z.source ∧ Motion.Path ⟨[],g⟩ j z.scratch ∧ i+j+1 ≤ z.paid) ∧
    (∀ u v i j, Motion.Path u i z.source → Motion.Path v j z.scratch →
      cells u+cells v ≤ 2*s.length) ∧
    (∀ i, size (after .copy i (entry z.scratch z.source)) ≤ 2*s.length)

theorem cuts (es : List (Bus (w+1))) : Cuts es := by
  unfold Cuts
  intro s key g fit x z r
  have done : z = ⟨⟨[],s⟩,⟨s,[]⟩,Dense.present es key,es.length+5*s.length+1⟩ := by
    have empty := vacate_empty s.reverse g (by rw [List.length_reverse]; exact fit)
    dsimp only [z,x,s] at empty ⊢
    rw [scan_eq,empty]
  have out : r = ⟨x,⟨[],s.reverse⟩,Dense.present es key,perRow es⟩ := probe_eq key es g fit
  have atStop : cells z.source+cells z.scratch = 2*s.length := by
    simp only [done,cells,List.length_nil]
    omega
  rw [out]
  refine ⟨rfl,rfl,rfl,rfl,atStop,?_,?_,?_⟩
  · obtain ⟨i,j,a,b,c⟩ := scan_paths key x ⟨[],g⟩ ⟨false,0⟩ 0
    rw [zero_add] at c
    exact ⟨i,j,a,b,c⟩
  · intro u v i j a b
    exact (Nat.add_le_add a.grows b.grows).trans atStop.le
  · intro i
    refine (turn_room z.scratch z.source i).2.2.2.trans ?_
    simp only [done,cells,List.length_nil]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.write_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.scan_paths
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.cuts
