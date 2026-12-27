import URMTableTagFields
import URMForestColumns

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags
open KeyBits
variable {d v m : ℕ}

/-- The last bit of a gathered length is redundant when the size
fits in d bits. The wire selection is independent of its value. -/
def low (x : Bus (d+1)) : Bus d := fun i => x i.castSucc

theorem low_digits (d n : ℕ) : low (digits (d+1) n) = digits d n := by
  induction d generalizing n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ d ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change digits (d+2) n 0 = digits (d+1) n 0
      simp only [digits,Fin.cases_zero]
    · change digits (d+2) n j.castSucc.succ = digits (d+1) n j.succ
      simp only [digits,Fin.cases_succ]
      exact congrFun (ih (n/2)) j

theorem low_eq (x : Bus (d+1)) {n : ℕ} (h : number (d+1) x = n) :
    low x = digits d n := by
  have eq : x = digits (d+1) n := by
    apply Linker.number_injective (d+1)
    have fit : n < 2^(d+1) := by
      rw [← h]
      exact number_lt _ _
    rw [number_digits _ _ fit]
    exact h
  rw [eq,low_digits]

/-- Run directly on the private and occurrence length wires.
The body can already include an arbitrary suffix. -/
def fromColumns (z : Columns v m d) (xs : List Bool) :=
  frame (low z.privateSize) (low z.edgeSize) xs

theorem fromColumns_eq (B T : Finset (Fin v)) (t : URMForestLift.Reduction.Tree (Fin m) (Fin v))
    (cover : Fin v → Bool) (w : Fin m → Weight) (r : Token v m → Bus (d+1))
    (hv : v < 2^d) (hm : m < 2^d) (xs : List Bool) :
    let u := (t.vertices \ B).card
    let e := t.edges.card
    fromColumns (treeColumns B T t cover w r).value xs =
      ⟨tag u (tag e xs),5*d*((u+1)+(e+1)),(u+1)+(e+1)⟩ := by
  have lengths := treeColumns_lengths B T t cover w r hv hm
  simp only [fromColumns,low_eq _ lengths.2.1,low_eq _ lengths.2.2]
  exact frame_eq ((mask_size (t.vertices \ B)).trans_lt hv) ((mask_size t.edges).trans_lt hm) xs

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags.low_digits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags.low_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Tags.fromColumns_eq
