import URMReverseBankInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank
open Dense
open Forest.Stream.Returns (Head)
open Sequential.Serial.Ribbon.Spindle (cells)
open Sequential.Serial.Ribbon.Spindle.ForkStep (size after)
open Sequential.Serial.Ribbon.Spindle.ForkStep.Turn (entry turn_room)
variable {w n m g : ℕ}

/-- Both reads project to charged motions on the actual heads.
The lower bound includes the final empty-tag test. -/
theorem fold_paths (t x e y : Head) (b : Columns (w+1) n m g) (a p : ℕ) :
    let z := fold w n m g t x e y b a p
    ∃ i j, Motion.Path t i z.tags ∧ Motion.Path x j z.data ∧ p+i+j+1 ≤ z.paid := by
  rw [fold]
  split
  · exact ⟨0,0,.idle _,.idle _,le_rfl⟩
  · rename_i h
    let r := readRow (w+1) n t x
    let z := probe r.row.tag e y
    let c := insertRow z.hit.value r.row b
    let u := a+z.hit.gates+partitionCost (w+1) n m g
    let q := p+1+r.paid+z.paid
    obtain ⟨i,ht,ct⟩ := Motion.pop (w+1) t.live t.free [] 0
    obtain ⟨j,hx,cx⟩ := Motion.pop (width n) x.live x.free [] 0
    have paid : i+j ≤ r.paid := by
      simp only [r,readRow,ct,cx,zero_add]
      omega
    obtain ⟨l,k,lt,lx,le⟩ := fold_paths r.tags r.data z.source z.scratch c u q
    refine ⟨i+l,j+k,.chain ht lt,.chain hx lx,?_⟩
    change p+(i+l)+(j+k)+1 ≤ (fold w n m g r.tags r.data z.source z.scratch c u q).paid
    unfold q at le ⊢
    omega
termination_by t.live.length
decreasing_by exact readRow_lt w n t x h

def room (d n m g H : ℕ) :=
  2*(H*d)+2*(H*width n)+(d+width n)+2*area d n m g

/-- Reserve the grouped tag source, the tag head, both dense
heads, one row and two copies of the columns. The other heads
and the probe register are already charged separately. -/
def Fits (d n m g H : ℕ) (ts ds : List Bool) : Prop :=
  Motion.Path (Motion.fresh []) (2*ts.length) (Motion.fresh ts.reverse) ∧
  (∀ (f : List Bool) (i : ℕ),
    ts.length+ts.length+size (after .copy i (entry ⟨ds,f⟩ (Motion.fresh [])))+
      (d+width n)+2*area d n m g ≤ room d n m g H+f.length) ∧
  (∀ (t x : Head) (i j : ℕ), Motion.Path t i ⟨[],ts⟩ → Motion.Path x j ⟨[],ds⟩ →
    ts.length+cells t+ds.length+cells x+(d+width n)+2*area d n m g ≤ room d n m g H)

theorem fits (m g : ℕ) (xs : List (PairData (w+1) n)) :
    Fits (w+1) n m g xs.length (names xs) (fields xs) := by
  have write := Motion.sending (names xs) []
  rw [send_eq,List.append_nil] at write
  obtain ⟨tags,data⟩ := lengths xs
  refine ⟨write,?_,?_⟩
  · intro f i
    have le := (turn_room ⟨fields xs,f⟩ (Motion.fresh []) i).2.2.2
    simp only [cells,Motion.fresh,List.length_nil,zero_add] at le
    unfold room
    omega
  · intro t x i j a b
    have le := Nat.add_le_add a.grows b.grows
    change cells t+cells x ≤ (0+(names xs).length)+(0+(fields xs).length) at le
    unfold room
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank.fold_paths
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank.fits
