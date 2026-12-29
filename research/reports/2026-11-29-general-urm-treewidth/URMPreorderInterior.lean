import URMPreorderTracks
import URMPreorderNamed

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion
open Sequential.Serial.Ribbon.Spindle (cells)
open Forest.Stream.Returns (Head)
variable {b d : ℕ}

/-- A cut may be taken separately on each tape. Its remaining
movements bound both the cut size and the work still to pay. -/
def Cut (x : Device) (i : ℕ) (y : Device) : Prop :=
  ∃ a c e z, Path x.input a y.input ∧ Path (fresh x.out) c (fresh y.out) ∧
    Path x.saved e y.saved ∧ Path x.active z y.active ∧ i = a+c+e+z

theorem Cut.bound {x y z : Device} {i j : ℕ} (_left : Cut x i y) (right : Cut y j z)
    (le : cost x+i+j ≤ cost z) : size y ≤ size z ∧ cost x+i ≤ cost z := by
  obtain ⟨a,c,e,l,p,q,r,s,h⟩ := right
  have hp := p.grows
  have hq := q.grows
  have hr := r.grows
  have hs := s.grows
  simp only [fresh,cells,List.length_nil,add_zero] at hq
  simp only [size,space,tapes]
  constructor <;> omega

/-- Choose any dispatch, including the loading pass, then any
paid split of its bit paths. The next boundary has room for all
the cuts. Later reads may overwrite, but cannot shrink, the tapes. -/
def Inside (r : Bank b d) (n : ℕ) (h : Head) (g : List Bool) (u : Device) (paid : ℕ) : Prop :=
  let atStep := fun i => drive b d i (load r h g)
  ∃ i x a c, i ≤ n ∧
    ((i = 0 ∧ x = empty h g) ∨ ∃ j, i = j+1 ∧ x = atStep j) ∧
    Cut x a u ∧ Cut u c (atStep i) ∧
    cost x+a+c ≤ cost (atStep i) ∧ paid = cost x+a

theorem inside_le (r : Bank b d) (n : ℕ) (h : Head) (g : List Bool)
    {u : Device} {paid : ℕ} (hu : Inside r n h g u paid) :
    let y := drive b d n (load r h g)
    size u ≤ size y ∧ paid ≤ cost y := by
  obtain ⟨i,x,a,c,le,_,left,right,charge,eq⟩ := hu
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  have last := (all_steps b d j (drive b d i (load r h g))).bound
  have first := left.bound right charge
  rw [eq,drive_add]
  exact ⟨first.1.trans last.1,first.2.trans last.2⟩

/-- Every step has a paid path. Taking the whole of this path
before the cut recovers each actual boundary. -/
theorem boundary (r : Bank b d) (n : ℕ) (h : Head) (g : List Bool) (i : ℕ) (le : i ≤ n) :
    ∃ p, Inside r n h g (drive b d i (load r h g)) p := by
  let y := drive b d i (load r h g)
  have before : ∃ x, ((i = 0 ∧ x = empty h g) ∨
      ∃ j, i = j+1 ∧ x = drive b d j (load r h g)) ∧ Tracks x y := by
    unfold y
    cases i with
    | zero => exact ⟨_,.inl ⟨rfl,rfl⟩,initial r h g⟩
    | succ j =>
      rw [Nat.succ_eq_add_one,drive_add]
      exact ⟨_,.inr ⟨j,rfl,rfl⟩,single b d _⟩
  obtain ⟨x,hx,a,c,e,z,p,q,s,t,hp⟩ := before
  refine ⟨cost x+(a+c+e+z),i,x,a+c+e+z,0,le,hx,⟨a,c,e,z,p,q,s,t,rfl⟩,
    ⟨0,0,0,0,.idle _,.idle _,.idle _,.idle _,rfl⟩,?_,rfl⟩
  change cost x+(a+c+e+z)+0 ≤ cost y
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion.Cut.bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion.inside_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion.boundary
