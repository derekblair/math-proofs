import URMCanonRoot

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense
variable {d k : ℕ} {α : Type}

/-- Fixed wiring for a one-place shift. The index test is independent
of both the data and the decision bit. -/
def shiftIn (a : Bus d) (xs : Fin k → Bus d) (i : Fin k) : Bus d :=
  if i.val = 0 then a else xs ⟨i.val-1,by omega⟩

/-- Process from the right. Each step either inserts the current
word at the front or keeps the old buffer. Never inspect the number
of hits in the suffix. -/
def compact (k : ℕ) : List (Bool × Bus d) → Output (Fin k → Bus d)
  | [] => ⟨fun _ => zero d,0⟩
  | a::xs =>
    let t := compact k xs
    ⟨fun i => (selectBus d a.1 (shiftIn a.2 t.value i) (t.value i)).value,
      t.gates + k*(3*d)⟩

theorem compact_gates (k : ℕ) (xs : List (Bool × Bus d)) :
    (compact k xs).gates = xs.length * (k*(3*d)) := by
  induction xs with
  | nil => simp [compact]
  | cons a xs ih => simp only [compact,ih,List.length_cons,Nat.succ_mul]

/-- Correct even when more than k entries match. Only the first k
matching words can be addressed. -/
theorem compact_at (p : α → Bool) (bits : α → Bus d) (xs : List α)
    (i : Fin k) (x : α) (h : (xs.filter p)[i.val]? = some x) :
    (compact k (xs.map fun a => (p a,bits a))).value i = bits x := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a xs ih =>
    simp only [List.map_cons,compact,selectBus_spec]
    by_cases hp : p a = true
    · rw [if_pos hp]
      have front : (a::xs).filter p = a::xs.filter p := by rw [List.filter_cons,if_pos hp]
      rw [front] at h
      by_cases first : i.val = 0
      · rw [shiftIn,if_pos first]
        have eq : a = x := by simpa [first] using h
        rw [eq]
      · let j : Fin k := ⟨i.val-1,by omega⟩
        have next : i.val = j.val+1 := by dsimp [j]; omega
        rw [next,List.getElem?_cons_succ] at h
        rw [shiftIn,if_neg first]
        exact ih j h
    · have skip : (a::xs).filter p = xs.filter p := by rw [List.filter_cons,if_neg hp]
      rw [skip] at h
      rw [if_neg hp]
      exact ih i h

theorem compact_exact (p : α → Bool) (bits : α → Bus d) (xs : List α)
    (ys : Fin k → α) (h : xs.filter p = List.ofFn ys) :
    (compact k (xs.map fun a => (p a,bits a))).value = fun i => bits (ys i) := by
  funext i
  refine compact_at p bits xs i (ys i) ?_
  rw [h]
  apply List.getElem?_eq_some_iff.mpr
  exact ⟨by simpa using i.isLt,by rw [List.getElem_ofFn]⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.compact_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.compact_at
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.compact_exact
