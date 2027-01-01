import URMForestNumbered
import URMLinkCounter

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Finset
variable {I : Type} {d : ℕ}

/-- Count enabled positions strictly below a target word. Equal ranks
at different positions contribute separately. The comparison carry
is masked and fed directly into the low end of a wider adder. -/
def rankCount (a : I → Bool) (z : I → Bus d) (target : Bus d) : List I → Output (Bus (d+1))
  | [] => ⟨digits (d+1) 0,0⟩
  | i::xs =>
    let t := rankCount a z target xs
    let c := Linker.distance target (z i)
    let u := ripple (d+1) t.value (zero (d+1)) (a i && c.value.2)
    ⟨u.value.1,t.gates + (c.gates+1+u.gates)⟩

theorem rankCount_gates (a : I → Bool) (z : I → Bus d) (target : Bus d) (xs : List I) :
    (rankCount a z target xs).gates = xs.length * (6*d+1+5*(d+1)) := by
  induction xs with
  | nil => simp [rankCount]
  | cons i xs ih =>
    simp only [rankCount,ih,Linker.distance_gates,ripple_gates,List.length_cons,Nat.succ_mul]

theorem rankCount_miss (h : ℕ) (u : Bus h) :
    (ripple h u (zero h) false).value.1 = u := by
  have eq := ripple_spec h u (zero h) false
  rw [number_zero,show bit false = 0 from rfl] at eq
  have bound := number_lt h u
  apply Linker.number_injective h
  cases e : (ripple h u (zero h) false).value.2 with
  | false => rw [e,show bit false = 0 from rfl,mul_zero] at eq; omega
  | true => rw [e,show bit true = 1 from rfl,mul_one] at eq; omega

theorem rankCount_spec [DecidableEq I] (a : I → Bool) (r : I → ℕ) (x : ℕ) (xs : List I)
    (hr : ∀ i, r i < 2^d) (hx : x < 2^d) (nd : xs.Nodup) (fit : xs.length < 2^(d+1)) :
    (rankCount a (fun i => digits d (r i)) (digits d x) xs).value =
      digits (d+1) (xs.toFinset.filter (fun i => a i = true ∧ r i < x)).card := by
  induction xs with
  | nil => simp [rankCount]
  | cons i xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [List.length_cons] at fit
    have prev := ih tail (by omega)
    have cmp : (Linker.distance (digits d x) (digits d (r i))).value.2 = true ↔ r i < x := by
      have spec := Linker.distance_spec hx (hr i)
      constructor
      · intro h
        by_contra bad
        exact Bool.false_ne_true (((spec.2 bad).symm).trans h)
      · intro lt
        exact congrArg Prod.snd (spec.1 lt)
    have hit : (a i && (Linker.distance (digits d x) (digits d (r i))).value.2) = true ↔
        a i = true ∧ r i < x := by rw [Bool.and_eq_true,cmp]
    simp only [rankCount,prev,List.toFinset_cons,filter_insert]
    by_cases h : a i = true ∧ r i < x
    · have newPos : i ∉ xs.toFinset.filter (fun j => a j = true ∧ r j < x) :=
        fun hj => fresh (List.mem_toFinset.mp (mem_filter.mp hj).1)
      have room : (xs.toFinset.filter (fun j => a j = true ∧ r j < x)).card + 1 < 2^(d+1) :=
        lt_of_le_of_lt (Nat.add_le_add_right
          ((card_filter_le _ _).trans (List.toFinset_card_le xs)) 1) fit
      rw [if_pos h,card_insert_of_notMem newPos,hit.mpr h]
      exact Linker.tick_value room
    · have off (b : Bool) : b ≠ true → b = false := by cases b <;> decide
      rw [if_neg h,off _ (mt hit.mp h)]
      exact rankCount_miss _ _

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.rankCount_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.rankCount_miss
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.rankCount_spec
