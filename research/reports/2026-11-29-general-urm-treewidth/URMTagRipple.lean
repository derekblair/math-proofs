import URMTagTransfer

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes
open Forest.Stream.Returns (Head putBit)
open Forest.TableTape
variable {d : ℕ}

/-- Read the source once, routing each low bit straight to the scratch
head. The right operand is one fixed bit repeated at every position. -/
def sweep : ℕ → Bool → Bool → Head → Head → Head × Head × Bool × List Event
  | 0, _, c, s, t => (s,t,c,[])
  | _+1, _, c, ⟨[],f⟩, t => (⟨[],f⟩,t,c,[.short])
  | n+1, y, c, ⟨x::xs,f⟩, t =>
    let a := (cell x y c).value
    let z := sweep n y a.2 ⟨xs,x::f⟩ (putBit a.1 t)
    (z.1,z.2.1,z.2.2.1,.pop x :: .add x y c :: write a.1 t :: z.2.2.2)

theorem sweep_eq (x : Bus d) (y c : Bool) (f t g : List Bool) :
    let z := (ripple d x (fun _ => y) c).value
    ∃ es, sweep d y c ⟨List.ofFn x,f⟩ ⟨t,g⟩ =
      (⟨[],(List.ofFn x).reverse ++ f⟩,
       ⟨(List.ofFn z.1).reverse ++ t,Forest.Stream.OperandTape.vacate (List.ofFn z.1) g⟩,
       z.2,es) ∧ Bill es (9*d) (d-g.length) := by
  dsimp only
  induction d generalizing c f t g with
  | zero =>
    refine ⟨[],?_,by simp [Bill,work,gain]⟩
    simp [List.ofFn_zero,sweep,ripple,Forest.Stream.OperandTape.vacate]
  | succ d ih =>
    let a := (cell (x 0) y c).value
    obtain ⟨es,e,b⟩ := ih (fun i => x i.succ) a.2 (x 0::f) (a.1::t) g.tail
    refine ⟨.pop (x 0) :: .add (x 0) y c :: write a.1 ⟨t,g⟩ :: es,?_,?_⟩
    · simp only [a] at e
      simp only [a,ripple,List.ofFn_succ,Fin.cases_zero,Fin.cases_succ,sweep,putBit,e,
        List.reverse_cons,List.append_assoc,List.singleton_append,Forest.Stream.OperandTape.vacate]
    · have h := ((b.push a.1 t g).add (x 0) y c).pop (x 0)
      rw [List.length_tail] at h
      exact h.adjust (by omega) (by omega)

def word (x : Bus d) := Motion.fresh (List.ofFn x)
def empty (g : List Bool) : Head := ⟨[],g⟩

def changeBy (d : ℕ) (inc : Bool) (s t : Head) : Head × Head × Bool × List Event :=
  let a := sweep d (!inc) inc s t
  let b := turn d a.2.1 a.1
  (b.2.1,b.1,a.2.2.1,.seed inc :: (a.2.2.2 ++ b.2.2))

theorem change_eq (x : Bus d) (inc : Bool) (g : List Bool) (fit : g.length = d) :
    let z := (ripple d x (fun _ => !inc) inc).value
    ∃ es, changeBy d inc (word x) (empty g) =
      (word z.1,empty (List.ofFn z.1),z.2,es) ∧ Bill es (13*d+1) 0 := by
  intro z
  obtain ⟨a,h,b⟩ := sweep_eq x (!inc) inc [] [] g
  let s := List.ofFn z.1
  let r := (List.ofFn x).reverse
  have ls : s.length = d := List.length_ofFn
  have lr : r.length = d := by simp [r]
  have done := vacated s g (by omega)
  obtain ⟨e,t,k⟩ := turn_eq s.reverse [] [] r
  simp only [List.length_reverse,ls,lr,List.reverse_reverse,List.append_nil,
    vacated s.reverse r (by rw [List.length_reverse,ls,lr] <;> exact le_rfl)] at t k
  refine ⟨.seed inc :: (a ++ e),?_,?_⟩
  · simp only [List.append_nil] at h
    change sweep d (!inc) inc (word x) (empty g) =
      (empty r,⟨s.reverse,Forest.Stream.OperandTape.vacate s g⟩,z.2,a) at h
    rw [done] at h
    simp only [changeBy,h]
    simp only [empty,t]
    <;> rfl
  · exact ((b.join k).seed inc).adjust (by omega) (by omega)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.sweep
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.sweep_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.changeBy
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.change_eq
