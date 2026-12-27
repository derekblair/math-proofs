import URMTableRawTags

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw
open Sequential
variable {h : ℕ}

structure Meter (α : Type) where
  value : α
  gates : ℕ
  tests : ℕ

/-- Materialize the fields for rendering. Only the carry controls
the length. The tests here exclude the earlier marker and tag tests. -/
def fixed (x : Bus h) (xs : List Bool) : Meter (Readout (List Bool)) :=
  let z := down x
  if z.value.2 then
    match xs with
    | [] => ⟨⟨[],[],0⟩,z.gates,1⟩
    | y::ys =>
      let t := fixed z.value.1 ys
      ⟨⟨y::t.value.value,t.value.rest,t.value.reads+1⟩,z.gates+t.gates,t.tests+1⟩
  else ⟨⟨[],xs,0⟩,z.gates,1⟩
termination_by structural xs

theorem fixed_le (x : Bus h) (xs : List Bool) :
    (fixed x xs).value.rest.length ≤ xs.length := by
  induction xs generalizing x with
  | nil =>
    rw [fixed]
    cases e : (down x).value.2 <;> simp [e]
  | cons y ys ih =>
    rw [fixed]
    cases e : (down x).value.2 with
    | false => simp [e]
    | true =>
      simp only [e,if_true,if_pos (rfl : true = true)]
      exact (ih (down x).value.1).trans (Nat.le_succ _)

theorem fixed_eq (xs tail : List Bool) (fit : xs.length < 2^h) :
    fixed (digits h xs.length) (xs ++ tail) =
      ⟨⟨xs,tail,xs.length⟩,5*h*(xs.length+1),xs.length+1⟩ := by
  induction xs with
  | nil =>
    rw [fixed]
    simp [down_zero,down_gates]
  | cons y ys ih =>
    rw [List.length_cons] at fit
    rw [List.length_cons,List.cons_append,fixed]
    simp only [down_succ fit,down_gates,if_true,if_pos (rfl : true = true),
      ih (by omega)]
    congr 1 <;> ring

/-- Interpret the buffer at its declared width. Out-of-range
padding is immaterial on a complete field. -/
def ports (xs : List Bool) : Bus h := fun i => xs[i.val]?.getD false

theorem ports_eq (x : Bus h) : ports (List.ofFn x) = x := by
  funext i
  have hi : i.val < (List.ofFn x).length := by simpa using i.isLt
  simp only [ports,List.getElem?_eq_getElem hi,Option.getD_some,List.getElem_ofFn]

theorem fixed_bus {k : ℕ} (x : Bus k) (tail : List Bool) (fit : k < 2^h) :
    fixed (digits h k) (List.ofFn x ++ tail) =
      ⟨⟨List.ofFn x,tail,k⟩,5*h*(k+1),k+1⟩ := by
  simpa only [List.length_ofFn] using fixed_eq (h := h) (List.ofFn x) tail
    (by simpa only [List.length_ofFn] using fit)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.fixed_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.fixed_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.ports_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.fixed_bus
