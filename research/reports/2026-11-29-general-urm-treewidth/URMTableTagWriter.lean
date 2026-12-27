import URMTableRawFixed

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags
open KeyBits
variable {d : ℕ}

/-- Emit the carry itself, including the terminating zero. The
static unrolling limit is independent of the input word. -/
def write : ℕ → Bus d → List Bool → Raw.Meter (List Bool)
  | 0, _, xs => ⟨xs,0,0⟩
  | k+1, x, xs =>
    let z := down x
    if z.value.2 then
      let t := write k z.value.1 xs
      ⟨true::t.value,z.gates+t.gates,t.tests+1⟩
    else ⟨false::xs,z.gates,1⟩

theorem write_eq (n fuel : ℕ) (fit : n < 2^d) (enough : n < fuel) (xs : List Bool) :
    write fuel (digits d n) xs = ⟨tag n xs,5*d*(n+1),n+1⟩ := by
  induction n generalizing fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ k => simp [write,down_zero,down_gates,tag]
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ k =>
      simp only [write,down_succ fit,down_gates,if_true,if_pos (rfl : true = true),
        ih k (by omega) (by omega),tag]
      congr 1 <;> ring

/-- Prepend both tags to arbitrary fixed fields. Neither the
payload nor its length controls either loop. -/
def frame (x y : Bus d) (xs : List Bool) : Raw.Meter (List Bool) :=
  let v := write (2^d) y xs
  let u := write (2^d) x v.value
  ⟨u.value,u.gates+v.gates,u.tests+v.tests⟩

theorem frame_eq {u v : ℕ} (hu : u < 2^d) (hv : v < 2^d) (xs : List Bool) :
    frame (digits d u) (digits d v) xs =
      ⟨tag u (tag v xs),5*d*((u+1)+(v+1)),(u+1)+(v+1)⟩ := by
  simp only [frame,write_eq v _ hv hv,write_eq u _ hu hu,Nat.mul_add]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags.write_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags.frame_eq
