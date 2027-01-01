import URMSieveLoopControl

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop
open Forest.Stream.Returns (Head putBit getBit)

open Spindle (cells)
open Routing

theorem Path.peak {x y : State} {j p : ℕ} (tr : Path x j p y)
    (halt : step y = none) (i : ℕ) : size (after i x) ≤ size y := by
  revert i
  revert halt
  induction tr with
  | nil =>
    intro halt i
    cases i <;> simp only [after,halt,le_refl]
  | cons go _ ih =>
    intro halt i
    cases i with
    | zero => exact (step_spec go).1.trans (ih halt 0)
    | succ i => simp only [after,go]; exact ih halt i

/-- Every prefix including selector tests and field boundaries.
The trailing bits may be unrelated to the histogram. -/
theorem room {m : ℕ} (k : Bus (m+1)) (x : Bus (width m)) (t f g h r : List Bool)
    (p i : ℕ) :
    let a : Head := ⟨List.ofFn k,f⟩
    let u : Reader := ⟨⟨List.ofFn (zero (m+1)),g⟩,⟨List.ofFn x ++ t,h⟩,r,p⟩
    size (after i (wait a u false false)) ≤
      cells a+cells u.acc+cells u.tape+max r.length (m+1) := by
  intro a u
  obtain ⟨_,tr,_⟩ := scan a u false false
  obtain ⟨b,bound,eq⟩ := readFields_eq k x t f g h r p
  refine (tr.peak rfl i).trans ?_
  simp only [a,u,eq,finish,size,cells,List.length_nil,List.length_append,
    List.length_reverse,List.length_ofFn]
  omega

theorem fresh_room {m : ℕ} (k : Bus (m+1)) (x : Bus (width m)) (p i : ℕ) :
    size (after i (wait ⟨List.ofFn k,[]⟩
      ⟨⟨List.ofFn (zero (m+1)),[]⟩,⟨List.ofFn x,[]⟩,[],p⟩ false false)) ≤
        width m+3*(m+1) := by
  have h := room k x [] [] [] [] [] p i
  simp only [List.append_nil,cells,List.length_nil,List.length_ofFn] at h
  exact h.trans (by omega)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop.Path.peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop.room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop.fresh_room
