import URMRawStore

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)

open Forest.Stream.Returns (Head)
open Spindle (size)

def scanRows : List Bool → List Bool → Held → Head × Held
  | [], f, v =>
    (⟨[],f⟩,⟨{v.data with work := v.data.work+1},v.lock⟩)
  | b::bs, f, v => scanRows bs (b::f) (nextRow b v)

theorem scanRows_spec (bs f : List Bool) {v : Held} {d : ℕ} {h : Cursor}
    {old : Option (List Bool)} (r : ℕ) (ok : matchesHit v d h old) :
    let z := scanRows bs f v
    let a := gather bs (marks d) h old r
    z.1.live = [] ∧ Spindle.cells z.1 = Spindle.cells ⟨bs,f⟩ ∧
      matchesHit z.2 d a.head a.hit ∧
      z.2.data.work ≤ v.data.work+bs.length*(22*d+9)+1 ∧
      size z.2.data ≤ size v.data+bs.length*(5*d) := by
  induction bs generalizing f v h old r with
  | nil =>
    refine ⟨rfl,rfl,?_,?_,?_⟩
    · exact ⟨ok.1,ok.2⟩
    · simp only [scanRows,List.length_nil,zero_mul,add_zero] <;> exact le_rfl
    · simp only [scanRows,size,List.length_nil,zero_mul,add_zero] <;> exact le_rfl
  | cons b bs ih =>
    obtain ⟨next,fee,space⟩ := nextRow_spec b ok
    obtain ⟨empty,rows,active,paid,cap⟩ := ih (f := b::f) (v := nextRow b v)
      (h := (draw d h).2) (old := keep b old (List.ofFn (draw d h).1)) (r := r+d) next
    simp only [scanRows,gather,Spindle.read_eq,field_eq,List.length_cons]
    refine ⟨empty,rows.trans ?_,active,?_,?_⟩
    · simp only [Spindle.cells,List.length_cons]
      omega
    · rw [Nat.succ_mul]
      omega
    · rw [Nat.succ_mul]
      omega

theorem gather_extent (bs : List Bool) (d : ℕ) (h : Cursor)
    (old : Option (List Bool)) (r : ℕ) :
    let a := gather bs (marks d) h old r
    a.head.saved.length ≤ h.saved.length + bs.length*d ∧
    (stash a.hit).length ≤ (stash old).length + bs.length*d := by
  induction bs generalizing h old r with
  | nil => simp [gather]
  | cons b bs ih =>
    let w := draw d h
    have room : w.2.saved.length ≤ h.saved.length+d := (HeadTape.draw_spec d h).2.2.2
    have more : (stash (keep b old (List.ofFn w.1))).length ≤ (stash old).length+d := by
      rw [(stash_next b old (List.ofFn w.1)).1]
      split <;> simp [add_comm]
    obtain ⟨u,v⟩ := ih w.2 (keep b old (List.ofFn w.1)) (r+d)
    simp only [gather,Spindle.read_eq,field_eq,List.length_cons,Nat.succ_mul]
    dsimp only [w] at room more u v
    constructor <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.scanRows_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.gather_extent
