import URMTagDouble

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes
open Forest.Stream.Returns (Head putBit)
variable {d : ℕ}

def clear : ℕ → Head → Head × List Event
  | 0, s => (s,[])
  | _+1, ⟨[],g⟩ => (empty g,[.short])
  | n+1, ⟨x::xs,g⟩ =>
    let r := clear n ⟨xs,x::g⟩
    (r.1,.pop x :: r.2)

def fill : ℕ → Head × List Event
  | 0 => (empty [],[])
  | n+1 =>
    let a := fill n
    (putBit false a.1,a.2 ++ [write false a.1])

theorem clear_eq (xs g : List Bool) :
    ∃ es, clear xs.length ⟨xs,g⟩ = (empty (xs.reverse ++ g),es) ∧ Bill es (2*xs.length) 0 := by
  induction xs generalizing g with
  | nil => exact ⟨[],rfl,by simp [Bill,work,gain]⟩
  | cons x xs ih =>
    obtain ⟨es,h,b⟩ := ih (x::g)
    refine ⟨.pop x :: es,?_,(b.pop x).adjust (by rw [List.length_cons]; omega) rfl⟩
    simp only [List.length_cons,clear,h,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem clear_word (x : Bus d) :
    ∃ es, clear d (word x) = (empty (List.ofFn x).reverse,es) ∧ Bill es (2*d) 0 := by
  simpa only [List.length_ofFn,List.append_nil,word,Motion.fresh] using clear_eq (List.ofFn x) []

theorem fill_eq (d : ℕ) :
    ∃ es, fill d = (word (digits d 0),es) ∧ Bill es (2*d) d := by
  induction d with
  | zero => exact ⟨[],by simp [fill,word,Motion.fresh,empty],by simp [Bill,work,gain]⟩
  | succ d ih =>
    obtain ⟨es,e,b⟩ := ih
    have h : Bill [write false (word (digits d 0))] 2 1 := by
      simp [Bill,write,word,Motion.fresh,gain,work]
    refine ⟨_,?_,(b.join h).adjust (by omega) (by omega)⟩
    simp only [fill,e,word,Motion.fresh,putBit,digits,List.ofFn_succ,
      Fin.cases_zero,Fin.cases_succ,List.tail_nil] <;> rfl

/-- Six working heads. The spent header stays separate. The temporary
used to turn the header becomes the right endpoint head. -/
inductive Mode where
  | outer | inner | done
  deriving DecidableEq

structure File where
  pc : Mode
  remaining : Head
  left : Head
  innerCount : Head
  right : Head
  scratch : Head
  tags : Head

def outside (r x : Bus d) (f k g s : List Bool) : File :=
  ⟨.outer,word r,word x,empty f,empty k,empty g,Motion.fresh s⟩

def inside (r x i y : Bus d) (g s : List Bool) : File :=
  ⟨.inner,word r,word x,word i,word y,empty g,Motion.fresh s⟩

def load (d : ℕ) (w : Head) : Head × File × List Event :=
  let a := turn d w (empty [])
  let b := turn d a.2.1 (empty [])
  let c := fill d
  (a.1,⟨.outer,b.2.1,c.1,empty [],b.1,empty [],empty []⟩,a.2.2 ++ b.2.2 ++ c.2)

theorem load_eq (x : Bus d) (f : List Bool) :
    let xs := List.ofFn x
    ∃ es, load d ⟨xs,f⟩ =
      (empty (xs.reverse ++ f),outside x (digits d 0) [] xs [] [],es) ∧
      Bill es (10*d) (3*d) := by
  intro xs
  have len : xs.length = d := List.length_ofFn
  obtain ⟨a,h,p⟩ := turn_eq xs f [] []
  simp only [len,List.append_nil,vacated xs [] (Nat.zero_le _),List.length_nil] at h p
  obtain ⟨b,k,q⟩ := turn_eq xs.reverse [] [] []
  simp only [List.length_reverse,len,List.reverse_reverse,List.append_nil,
    vacated xs.reverse [] (Nat.zero_le _),List.length_nil] at k q
  obtain ⟨c,j,r⟩ := fill_eq d
  refine ⟨a ++ b ++ c,?_,((p.join q).join r).adjust (by omega) (by omega)⟩
  simp only [load,empty,h,k,j] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.clear_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.clear_word
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.fill_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.load
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.load_eq
