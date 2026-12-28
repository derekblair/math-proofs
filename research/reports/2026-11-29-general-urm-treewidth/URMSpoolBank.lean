import URMSpoolBits

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
open KeyBits KeyBits.Canon Linker.Template

/-- Live portions of five stacks. Only the marks are plain bits.
A single action mark stack suffices for all nesting levels. -/
structure Bank where
  pile : List Bool
  rows : List Bool
  keys : List Bool
  items : List Bool
  acts : List Bool
  cost : ℕ

def fresh : Bank := ⟨[false],[false],[false],[false],[false],10⟩

/-- The pile receives the marked key in delivery order, whereas
both bodies use a temporary reversal. A rejected trial does nothing. -/
def accept (keyBits seedBits : List Bool) (z : Bank) : Bank :=
  let r := put (true::keyBits) z.pile z.cost
  let k := field keyBits z.keys r.2
  let a := field seedBits z.acts k.cost
  ⟨r.1,true::z.rows,k.out,true::z.items,a.out,a.cost+4⟩

def enter (z : Bank) : Bank := {z with items := false::z.items, cost := z.cost+2}

def leave (z : Bank) : Bank :=
  let a := seal z.items z.acts z.cost
  {z with items := true::a.rest, acts := a.out, cost := a.cost+2}

variable {b w n m : ℕ} {α : Type}

/-- The following strings and lengths occur in specifications only.
In particular the physical pile contains the reversal of *all*
bits of the desired stack, without its final stop. -/
def flipped (xs : List (State b)) :=
  xs.flatMap fun u => (true::encodeKey u).reverse

def bodies (xs : List (State b)) := xs.flatMap encodeKey

theorem flipped_spec (xs : List (State b)) (s : List Bool) :
    (TableTape.pile xs s).1 = (flipped xs).reverse ++ s := by
  induction xs generalizing s with
  | nil => rfl
  | cons u us ih =>
    rw [TableTape.pile]
    simp only [ih,Sequential.emit_spec,flipped,List.flatMap_cons,List.reverse_append,
      List.reverse_reverse,List.append_assoc]

theorem flipped_length (xs : List (State b)) :
    (flipped xs).length = (bodies xs).length + xs.length := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    simp only [flipped,bodies,List.flatMap_cons,List.length_append,List.length_reverse,
      List.length_cons] at ih ⊢
    omega

def ones : ℕ → List Bool → List Bool
  | 0, s => s
  | i+1, s => true::ones i s

theorem ones_add (i j : ℕ) (s : List Bool) : ones (i+j) s = ones i (ones j s) := by
  induction i with
  | zero => simp only [zero_add,ones]
  | succ i ih => rw [Nat.succ_add,ones,ones,ih]

theorem ones_stop (i : ℕ) (s : List Bool) : ones i (false::s) = tag i s := by
  induction i <;> simp_all only [ones,tag]

def painted (p : Codec α) (xs : List (State b)) (ys : List α) (z : Bank) (c : ℕ) : Bank :=
  ⟨cells (flipped xs) z.pile, ones xs.length z.rows, cells (bodies xs) z.keys,
    ones ys.length z.items, cells (ys.flatMap p.write) z.acts,z.cost+c⟩

/-- Leave seven units per pending mark for the future seal.
The two coefficients include the temporary and the pile pushes. -/
def budget (p : Codec α) (xs : List (State b)) (ys : List α) :=
  17*(bodies xs).length + 16*(ys.flatMap p.write).length + 9*(xs.length+ys.length)

/-- A callback acts on any existing contents. Its result stores
only bits and an observational counter, with no pending writers. -/
def Acts (p : Codec α) (xs : List (State b)) (ys : List α) (f : Bank → Bank) :=
  ∀ z, ∃ c, f z = painted p xs ys z c ∧ c ≤ budget p xs ys

theorem idle (p : Codec α) : Acts (b := b) p [] [] id := by
  intro z
  exact ⟨0,rfl,Nat.zero_le _⟩

def deliver (u : State b) (a : Linker.Seed w n m) (z : Bank) : Bank :=
  let r := TableTape.Tags.raw u
  accept r.value ((seedField w n m).write a) z

theorem deliver_spec (u : State b) (a : Linker.Seed w n m) :
    Acts (seedField w n m) [u] [a] (deliver u a) := by
  intro z
  refine ⟨17*(encodeKey u).length + 13*((seedField w n m).write a).length + 18,?_,?_⟩
  · simp only [deliver,TableTape.Tags.raw_eq,accept,put_eq,field_eq,painted,flipped,bodies,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_cons,List.length_nil,ones]
    congr 1 <;> omega
  · simp only [budget,bodies,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_cons,List.length_nil]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.flipped_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.flipped_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.ones_add
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.ones_stop
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.idle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.deliver_spec
