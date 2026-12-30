import URMPostorderLayout

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

/-- Fixed-size fields with an executable reader. The suffix law lets a
reader consume one field without knowing the number of following fields. -/
structure Codec (α : Type) (n : ℕ) where
  write : α → List Bool
  read : List Bool → Option (α × List Bool)
  fixed : ∀ x, (write x).length = n
  roundtrip : ∀ x tail, read (write x ++ tail) = some (x,tail)

namespace Codec
variable {α β : Type} {m n : ℕ}

theorem read_write (a : Codec α n) (x : α) : a.read (a.write x) = some (x,[]) := by
  simpa only [List.append_nil] using a.roundtrip x []

def toLayout (a : Codec α n) : Layout α n where
  write := a.write
  fixed := a.fixed
  inj := by
    intro x y h
    have eq := congrArg a.read h
    rw [read_write,read_write] at eq
    exact congrArg Prod.fst (Option.some.inj eq)

def flag : Codec Bool 1 where
  write x := [x]
  read := fun
    | [] => none
    | x :: xs => some (x,xs)
  fixed _ := rfl
  roundtrip _ _ := rfl

def via (a : Codec α n) (pack : β → α) (unpack : α → β)
    (h : Function.LeftInverse unpack pack) : Codec β n where
  write x := a.write (pack x)
  read xs := (a.read xs).map fun p => (unpack p.1,p.2)
  fixed x := a.fixed (pack x)
  roundtrip x tail := by simp only [a.roundtrip,Option.map_some,h x]

def both (a : Codec α m) (b : Codec β n) : Codec (α × β) (m+n) where
  write p := a.write p.1 ++ b.write p.2
  read xs := (a.read xs).bind fun p =>
    (b.read p.2).map fun q => ((p.1,q.1),q.2)
  fixed p := by rw [List.length_append,a.fixed,b.fixed]
  roundtrip p tail := by simp [List.append_assoc,a.roundtrip,b.roundtrip]

/-- A vacant entry has a false tag followed by exactly one all-zero field. -/
def optional (a : Codec α n) : Codec (Option α) (n+1) where
  write x := x.isSome :: x.elim (List.replicate n false) a.write
  read := fun
    | [] => none
    | true :: xs => (a.read xs).map fun p => (some p.1,p.2)
    | false :: xs =>
      if xs.take n = List.replicate n false then some (none,xs.drop n) else none
  fixed x := by cases x <;> simp [a.fixed]
  roundtrip x tail := by
    cases x with
    | some y => simp [a.roundtrip]
    | none =>
      have h : (List.replicate n false).length = n := List.length_replicate
      simp [List.take_left' h,List.drop_left' h]

/-- Match the index directly. Building a chain of functions with
Fin.cases can evaluate all smaller indices at each lookup. -/
def prepend (x : α × (Fin n → α)) : Fin (n+1) → α
  | ⟨0,_⟩ => x.1
  | ⟨i+1,h⟩ => x.2 ⟨i,Nat.lt_of_succ_lt_succ h⟩

theorem prepend_split (f : Fin (n+1) → α) :
    prepend (f 0,fun i : Fin n => f i.succ) = f := by
  funext i
  rcases i with ⟨_|i,h⟩ <;> rfl

def vector (n : ℕ) (a : Codec α m) : Codec (Fin n → α) (n*m) := by
  induction n with
  | zero =>
    refine ⟨fun _ => [],fun xs => some (Fin.elim0,xs),fun _ => (zero_mul m).symm,?_⟩
    intro f tail
    have h : (Fin.elim0 : Fin 0 → α) = f := funext fun i => Fin.elim0 i
    simp only [h,List.nil_append]
  | succ n ih =>
    have e : (n+1)*m = m+n*m := by rw [Nat.succ_mul,add_comm]
    rw [e]
    exact (a.both ih).via (fun f => (f 0,fun i => f i.succ)) prepend prepend_split

def resize (a : Codec α m) (h : m = n) : Codec α n := h ▸ a

/-- The first bit on the tape is the least significant one. -/
def word (n : ℕ) : Codec (BitVec n) n :=
  ((vector n flag).resize (mul_one n)).via (fun (x : BitVec n) i => x.getLsbD i.val)
    (fun f => (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn) (by
      intro x
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE]
      simp [List.getD_eq_getElem?_getD,hi])

def byIndex (e : β ≃ Fin n) (a : Codec α m) : Codec (β → α) (n*m) :=
  (vector n a).via (fun f => f ∘ e.symm) (fun g => g ∘ e) (by
    intro f
    funext i
    simp)

def addressed (n : ℕ) (a : Codec α m) : Codec (BitVec n → α) (2^n*m) :=
  byIndex ⟨BitVec.toFin,BitVec.ofFin,fun _ => rfl,fun _ => rfl⟩ a

end Codec
end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Codec.read_write
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Codec.toLayout
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Codec.flag
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Codec.via
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Codec.both
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Codec.optional
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Codec.prepend_split
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Codec.vector
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Codec.word
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Codec.byIndex
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Codec.addressed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Codec.resize
