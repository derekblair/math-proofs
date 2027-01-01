import URMTableStore

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
open KeyBits Linker.Template Sequential

/-- A writer prepends bits to an arbitrary suffix and returns its
own write count. Composition runs each writer once. -/
abbrev Writer := List Bool → List Bool × ℕ

def literal (xs : List Bool) : Writer := fun s => emit s xs

def before (f g : Writer) : Writer := fun s =>
  let y := g s
  let x := f y.1
  (x.1,x.2+y.2)

theorem before_literal (xs ys : List Bool) :
    before (literal xs) (literal ys) = literal (xs ++ ys) := by
  funext s
  simp only [before,literal,emit_spec,List.append_assoc,List.length_append]

/-- Accumulate the unary marks and bodies separately. Closing a frame
adds one delimiter. There is no length pass over the output records. -/
structure Frame where
  marks : Writer
  bodies : Writer

def blank : Frame := ⟨literal [],literal []⟩
def unitFrame (w : Writer) : Frame := ⟨literal [true],w⟩
def cat (x y : Frame) : Frame :=
  ⟨before x.marks y.marks,before x.bodies y.bodies⟩
def closeFrame (x : Frame) : Writer := before x.marks (before (literal [false]) x.bodies)

variable {α : Type}

def frame (p : Codec α) (xs : List α) : Frame :=
  ⟨literal (xs.map fun _ => true),literal (xs.flatMap p.write)⟩

theorem frame_append (p : Codec α) (xs ys : List α) :
    cat (frame p xs) (frame p ys) = frame p (xs ++ ys) := by
  simp only [cat,frame,before_literal,List.map_append,List.flatMap_append]

theorem close_frame (p : Codec α) (xs : List α) :
    closeFrame (frame p xs) = literal ((series p).write xs) := by
  have marks (us : List α) (tail : List Bool) :
      (us.map fun _ => true) ++ (false::tail) = tag us.length tail := by
    induction us with
    | nil => rfl
    | cons a us ih => simp only [List.map_cons,List.cons_append,List.length_cons,tag,ih]
  simp only [closeFrame,frame,before_literal,List.cons_append,List.nil_append,marks,series]

theorem unit_frame (p : Codec α) (a : α) :
    unitFrame (literal (p.write a)) = frame p [a] := by
  simp [unitFrame,frame]

theorem frame_cons (p : Codec α) (xs : List α) (xss : List (List α)) :
    cat (unitFrame (closeFrame (frame p xs))) (frame (series p) xss) =
      frame (series p) (xs::xss) := by
  rw [close_frame,unit_frame,frame_append] <;> rfl

/-- The stack is built in the opposite direction to the script. The
existence of a list of source rows is used only for the prefix proof. -/
abbrev Stack (b : ℕ) := {w : Writer // ∃ xs : List (State b), w = TableTape.pile xs}

variable {b : ℕ}

def stacked (xs : List (State b)) : Stack b := ⟨TableTape.pile xs,xs,rfl⟩

/-- Capture just the encoded bits in a single push. -/
def pushKey (u : State b) : Stack b :=
  ⟨literal (true::encodeKey u),[u],by
    funext s
    simp only [literal,TableTape.pile,zero_add,Prod.mk.eta]⟩

theorem pushKey_eq (u : State b) : pushKey u = stacked [u] := by
  apply Subtype.ext
  funext s
  simp only [pushKey,stacked,literal,TableTape.pile,zero_add,Prod.mk.eta]

theorem pile_cat (xs ys : List (State b)) :
    before (TableTape.pile ys) (TableTape.pile xs) = TableTape.pile (xs ++ ys) := by
  funext s
  induction xs generalizing s with
  | nil => simp only [before,TableTape.pile,List.nil_append,add_zero,Prod.mk.eta]
  | cons u us ih =>
    simp only [before,TableTape.pile,List.cons_append] at ih ⊢
    have h := ih (emit s (true::encodeKey u)).1
    simp only [← h,Nat.add_assoc]

def pushBoth (x y : Stack b) : Stack b :=
  ⟨before y.val x.val,by
    obtain ⟨xs,hx⟩ := x.property
    obtain ⟨ys,hy⟩ := y.property
    exact ⟨xs ++ ys,by rw [hx,hy,pile_cat]⟩⟩

theorem pushBoth_eq (xs ys : List (State b)) :
    pushBoth (stacked xs) (stacked ys) = stacked (xs ++ ys) :=
  Subtype.ext (pile_cat xs ys)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.before_literal
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.frame_append
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.close_frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.unit_frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.frame_cons
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.pushKey_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.pile_cat
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.pushBoth_eq
