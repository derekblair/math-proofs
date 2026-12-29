import URMSpoolTree

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry
open Linker Linker.Template Linker.Producer
variable {b w n m : ℕ}

/-- Bank changes in execution order. A group can close only if the
actual item tape exposes a unary counter and its terminating zero. -/
inductive Emits : Bank → Bank → Prop where
  | refl (z : Bank) : Emits z z
  | push (z : Bank) (xs ys : List Bool) : Emits z (accept xs ys z)
  | beginGroup (z : Bank) : Emits z (enter z)
  | endGroup (z : Bank) (i : ℕ) (s : List Bool) (h : z.items = KeyBits.tag i s) :
      Emits z (leave z)
  | trans {a d e : Bank} : Emits a d → Emits d e → Emits a e

def Writes (step : Bank → Bank) := ∀ z, Emits z (step z)

theorem writes_fold {α : Type} (step : α → Bank → Bank)
    (ok : ∀ u, Writes (step u)) (xs : List α) (z : Bank) :
    Emits z (xs.foldr step z) := by
  induction xs with
  | nil => exact .refl z
  | cons u xs ih => exact .trans ih (ok u (xs.foldr step z))

theorem writes_deliver (u : State b) (a : Seed w n m) : Writes (deliver u a) :=
  fun z => .push z (TableTape.Tags.raw u).value ((seedField w n m).write a)

theorem writes_fixed (w n : ℕ) (r : ResultRow b m) : Writes (emitFixed w n r) :=
  writes_deliver r.1 (Seed.fixed (w := w) (loadValue n r.2))

theorem writes_maybe {β : Type} (w n : ℕ) (row : β → ResultRow b m) (x : Option β) :
    Writes (maybeRow w n row x) := by
  cases x with
  | none => exact fun z => .refl z
  | some y => exact writes_fixed w n (row y)

theorem writes_optional (n : ℕ) (seed : Wires n m → Seed w n m) (factor : Word m)
    (x : Option (URMForestLift.Reduction.Output.Entry b)) :
    Writes (optionalRow n seed factor x) := by
  cases x with
  | none => exact fun z => .refl z
  | some y =>
    let r := KeyBits.Canon.rawFinish 0 factor y
    exact writes_deliver r.1 (seed (loadValue n r.2))

/-- Read the admitted codes in their actual fold order. An occupied
slot suppresses even the final fixed emission. -/
theorem writes_insert (w n m : ℕ) (x : Fin b) (u : State b) :
    Writes (emitAdd w n m x u) := by
  intro z
  simp only [emitAdd,feedCodes_eq]
  split
  · exact .refl z
  · refine Emits.trans ?_ (writes_fixed w n (m := m) (u,0,1) _)
    apply writes_fold
    intro c
    exact writes_fixed w n (m := m) (⟨u.1,u.2.1,(insertTrial u.2.2 x c).value⟩,0,1)

theorem writes_pair (w n m : ℕ) (u v : State b) : Writes (emitJoin w n m u v) := by
  intro z
  simp only [emitJoin,feedCodes_eq]
  apply writes_fold
  intro c
  exact writes_maybe w n (KeyBits.Canon.rawFinish 0 (1 : Word m)) (joinTrial u.2.2 v.2.2 c).value

/-- Take precedes skip on the bank. Either or both may be absent. -/
theorem writes_decisions (n m : ℕ) (e : Bus w) (x y : Fin b) (u : State b) :
    Writes (decideEdge n m e x y u) := by
  intro z
  exact Emits.trans
    (writes_optional n (Seed.take e) (-(base m : Word m)) (edgeTrial u.2.2 x y true).value z)
    (writes_optional n (Seed.skip e) (1 : Word m) (edgeTrial u.2.2 x y false).value _)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.writes_fold
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.writes_deliver
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.writes_fixed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.writes_maybe
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.writes_optional
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.writes_insert
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.writes_pair
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.writes_decisions
