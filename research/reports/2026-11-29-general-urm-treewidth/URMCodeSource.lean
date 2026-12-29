import URMCodeGates
import URMCodeStack
import URMCodeDrain

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
open Linker.Producer
open Sequential (pull_spec emit emit_spec)
variable {h b q d : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- A temporary record holds one child payload or the concatenated
pair. Its fixed width is supplied by the dimensions of the group. -/
structure Loaded (h : ℕ) where
  word : Bus h
  rest : List Bool
  writes : ℕ
  reads : ℕ

def loadChild (x : Bus h) (tail : List Bool) : Loaded h :=
  let w := emit tail (List.ofFn x)
  let r := Sequential.pull h w.1
  ⟨r.value,r.rest,w.2,r.reads⟩

theorem loadChild_eq (x : Bus h) (tail : List Bool) :
    loadChild x tail = ⟨x,tail,h,h⟩ := by
  simp only [loadChild,emit_spec,pull_spec,List.length_ofFn]

def addTraffic {α : Type} (n : ℕ) (t : Tally α) : Tally α :=
  ⟨t.value,t.gates,n+t.traffic,t.control⟩

def useChild (x : Bus h) (run : Bus h → Tally (List Bool)) :=
  let r := loadChild x []
  addTraffic (r.writes+r.reads) (run r.word)

theorem useChild_eq (x : Bus h) (run : Bus h → Tally (List Bool)) :
    useChild x run = addTraffic (h+h) (run x) := by
  rw [useChild,loadChild_eq]

variable (a : Fin b → Bool) (f : Fin q ≃ E) (A : Finset (Code (Pins a E)))
    (gate : (Fin (b+q) → Bus d) → Output Bool)

/-- Only the proof of validity uses the specification of the test. -/
def consume (fit : Fintype.card (Pins a E) < 2^d)
    (u : Tally (List Bool)) (ok : AdmittedTape a f A d u.value) : Tally (List ↥A) :=
  let r := popPassing a f A List.cons fit u.value ok [] 0 0
  ⟨r.value,u.gates,u.traffic+r.reads,u.control+r.control⟩

variable (spec : ∀ c, (gate (fields a f d c)).value = true ↔ c ∈ A)
    (fit : Fintype.card (Pins a E) < 2^d)

include spec in
theorem source_ok (extra : ℕ) (u : Tally (List Bool))
    (eq : u = addTraffic extra (filterBits a f gate fit)) :
    AdmittedTape a f A d u.value := by
  subst u
  refine ⟨(enumerate a f f.surjective A).reverse,[],?_⟩
  simp only [addTraffic,filterBits_eq a f A gate spec fit,List.append_nil]

theorem cons_all {α : Type} (xs : List α) : xs.foldr List.cons [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

include spec in
/-- The list specialization for a fixed price per admission test.
The same stack will be drained directly into the trial fold. -/
theorem consume_eq (extra : ℕ) (u : Tally (List Bool))
    (eq : u = addTraffic extra (filterBits a f gate fit))
    (price : ℕ) (cost : ∀ z, (gate z).gates = price) (ok : AdmittedTape a f A d u.value) :
    let N := Fintype.card (Code (Pins a E))
    consume a f A fit u ok =
      ⟨enumerate a f f.surjective A,clockCost (b+q) d N + N*price,
        extra + (bankTraffic (b+q) d N + streamTraffic (b+q) d N A.card),
        controlCost N A.card⟩ := by
  have out := eq.trans (congrArg (addTraffic extra) (filterBits_eq a f A gate spec fit))
  have tape : u.value = framed a f d ((enumerate a f f.surjective A).reverse.map Subtype.val) ++ [] :=
    (congrArg Tally.value out).trans (List.append_nil _).symm
  have pop := pop_reverse a f A List.cons fit (enumerate a f f.surjective A) [] u.value ok tape []
  have len : (referenceCodes a f).length = Fintype.card (Code (Pins a E)) :=
    product_length a f
  have size := (enumeration a f f.surjective A).2.2
  have tests := test_sum (fun x => gate (fields a f d x)) (referenceCodes a f) price
    (fun x => cost (fields a f d x))
  simp only [consume,pop,cons_all]
  simp only [out,addTraffic,tests,len,size,streamTraffic,controlCost]
  congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.loadChild_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.useChild_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.source_ok
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.cons_all
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.consume_eq
