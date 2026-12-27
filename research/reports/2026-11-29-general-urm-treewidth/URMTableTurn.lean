import URMTableTape

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
open KeyBits KeyBits.Canon Linker.Template Sequential
variable {b : ℕ} {α : Type}

structure Pass (α : Type) where
  value : α
  tape : List Bool
  rest : List Bool
  traffic : ℕ
  control : ℕ

/-- Move whole records to the opposite stack, keeping the bits of
each record in order. The counters accumulate in the tail call.
The two units at the stop pay for the destination's initial zero
and for reading the source zero. -/
def turn (b : ℕ) (step : State b → α → α) :
    (xs : List Bool) → Prefix b xs → α → List Bool → ℕ → ℕ → Pass α
  | [], _, a, dst, bits, tests => ⟨a,dst,[],bits+1,tests⟩
  | false::xs, _, a, dst, bits, tests => ⟨a,dst,xs,bits+2,tests+1⟩
  | true::xs, ok, a, dst, bits, tests =>
    let h := (payloadField b).read xs
    let valid := split xs ok
    let w := emit dst (true::(payloadField b).write h.value)
    turn b step h.rest valid.2 (step (asState h.value valid.1) a) w.1
      (bits+(h.reads+1)+w.2) (tests+tagChecks h.value+1)
termination_by xs _ _ _ _ _ => xs.length
decreasing_by exact fetch_shorter b xs

theorem turn_eq (step : State b → α → α) (us : List (State b)) (tail xs : List Bool)
    (ok : Prefix b xs) (eq : xs = pack us ++ tail)
    (a : α) (vs : List (State b)) (s : List Bool) (bits tests : ℕ) :
    turn b step xs ok a (pack vs ++ s) bits tests =
      ⟨us.reverse.foldr step a,pack (us.reverse ++ vs) ++ s,tail,
        bits+2*(pack us).length,tests+checks us⟩ := by
  induction us generalizing xs a vs bits tests with
  | nil =>
    change xs = false::tail at eq
    subst xs
    rw [turn] <;> rfl
  | cons u us ih =>
    rw [pack,List.cons_append,List.append_assoc] at eq
    subst xs
    let rest := pack us ++ tail
    let body := encodeKey u ++ rest
    let h := (payloadField b).read body
    have good := split body ok
    have read := fetch_key u rest
    have value : h.value = payload u := congrArg Readout.value read
    have head := asState_eq h.value good.1 u value
    have suffix : h.rest = rest := congrArg Readout.rest read
    have count : h.reads = (encodeKey u).length := congrArg Readout.reads read
    have write : emit (pack vs ++ s) (true::(payloadField b).write h.value) =
        (pack (u::vs) ++ s,(encodeKey u).length+1) := by
      rw [value,emit_spec,pack,List.cons_append,List.cons_append,List.append_assoc] <;> rfl
    rw [turn]
    change turn b step h.rest good.2 (step (asState h.value good.1) a)
      (emit (pack vs ++ s) (true::(payloadField b).write h.value)).1
      (bits+(h.reads+1)+(emit (pack vs ++ s) (true::(payloadField b).write h.value)).2)
      (tests+tagChecks h.value+1) = _
    rw [head,write,count]
    rw [ih (xs := h.rest) (a := step u a) (vs := u::vs) good.2 suffix]
    simp only [value,List.reverse_cons,List.foldr_append,List.foldr_cons,List.foldr_nil,
      List.append_assoc,List.singleton_append,pack,List.length_cons,List.length_append,checks]
    congr 1 <;> omega

/-- Start with one fresh stop above a supplied suffix. -/
def passOnce (step : State b → α → α) (a : α) (xs : List Bool) (ok : Prefix b xs)
    (s : List Bool) : Pass α :=
  turn b step xs ok a (false::s) 0 0

theorem passOnce_eq (step : State b → α → α) (a : α) (us : List (State b))
    (tail xs : List Bool) (ok : Prefix b xs) (eq : xs = pack us ++ tail) (s : List Bool) :
    passOnce step a xs ok s =
      ⟨us.reverse.foldr step a,pack us.reverse ++ s,tail,2*(pack us).length,checks us⟩ := by
  simpa only [passOnce,List.append_nil,zero_add] using
    turn_eq step us tail xs ok eq a [] s 0 0

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.turn_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.passOnce_eq
