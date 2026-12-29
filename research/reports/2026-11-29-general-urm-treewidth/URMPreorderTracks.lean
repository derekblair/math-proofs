import URMPreorderActions

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion
open Forest.Stream.Returns (Head)
open Sequential.Serial.Ribbon.Spindle (cells)
variable {b d : ℕ}

def cost (x : Device) := x.cost+x.traffic
def size (x : Device) := space (tapes x) + cells x.active

/-- Project the bit movement onto each physical head. The four
paths have one shared allowance. Gate and control work can leave
slack. No synchronization of internal wires is asserted. -/
def Tracks (x y : Device) : Prop :=
  ∃ i j k l, Path x.input i y.input ∧ Path (fresh x.out) j (fresh y.out) ∧
    Path x.saved k y.saved ∧ Path x.active l y.active ∧ cost x+i+j+k+l ≤ cost y

theorem Tracks.idle (x : Device) : Tracks x x :=
  ⟨0,0,0,0,.idle _,.idle _,.idle _,.idle _,le_rfl⟩

theorem Tracks.chain {x y z : Device} (p : Tracks x y) (q : Tracks y z) : Tracks x z := by
  obtain ⟨i,j,k,l,a,b,c,d,h⟩ := p
  obtain ⟨u,v,w,r,e,f,g,m,t⟩ := q
  exact ⟨i+u,j+v,k+w,l+r,a.chain e,b.chain f,c.chain g,d.chain m,by omega⟩

theorem Tracks.bound {x y : Device} (p : Tracks x y) :
    size x ≤ size y ∧ cost x ≤ cost y := by
  obtain ⟨i,j,k,l,a,b,c,d,h⟩ := p
  have h₁ := a.grows
  have h₂ := b.grows
  have h₃ := c.grows
  have h₄ := d.grows
  simp only [fresh,cells,List.length_nil,add_zero] at h₂
  simp only [size,space,tapes]
  constructor <;> omega

def empty (h : Head) (g : List Bool) : Device := ⟨false,⟨[],[]⟩,h,[],⟨[],g⟩,0,0⟩

theorem initial (r : Bank b d) (h : Head) (g : List Bool) :
    Tracks (empty h g) (load r h g) := by
  refine ⟨0,0,0,(save r ⟨[],[]⟩).2,.idle _,.idle _,.idle _,saving _ _,?_⟩
  simp only [empty,load,cost,add_zero,zero_add,le_refl]

theorem single (b d : ℕ) (x : Device) : Tracks x (cycle b d x) := by
  let r := restore b d x.active
  let v : Cursor b d := ⟨if x.busy then some r.1 else none,x.input,x.out,x.saved,x.cost⟩
  let w := (step v).bank.getD (blank b d)
  obtain ⟨l,p,hp⟩ := restoring b d x.active
  obtain ⟨i,j,k,a,c,e,le⟩ := node_step v
  let q := save w r.2.1
  refine ⟨i,j,k,l+q.2,a,c,e,p.chain (saving w r.2.1),?_⟩
  change x.cost+x.traffic+i+j+k+(l+q.2) ≤ (step v).cost+(x.traffic+r.2.2+q.2)
  change x.cost+i+j+k ≤ (step v).cost at le
  change l ≤ r.2.2 at hp
  omega

theorem all_steps (b d n : ℕ) (x : Device) : Tracks x (drive b d n x) := by
  induction n generalizing x with
  | zero => exact Tracks.idle x
  | succ n ih => exact (single b d x).chain (ih _)

theorem drive_add (b d i j : ℕ) (x : Device) :
    drive b d (i+j) x = drive b d j (drive b d i x) := by
  induction i generalizing x with
  | zero => simp only [zero_add,drive]
  | succ i ih => rw [Nat.succ_add]; exact ih (cycle b d x)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion.Tracks.idle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion.Tracks.chain
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion.Tracks.bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion.initial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion.single
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion.all_steps
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion.drive_add
