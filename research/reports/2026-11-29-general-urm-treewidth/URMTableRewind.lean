import URMTableTurn

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
variable {b : ℕ} {α : Type}

theorem append_prices (us vs : List (State b)) :
    (pack (us ++ vs)).length + 1 = (pack us).length + (pack vs).length ∧
    checks (us ++ vs) + 1 = checks us + checks vs := by
  induction us with
  | nil => simp [pack,checks,add_comm]
  | cons u us ih =>
    obtain ⟨a,c⟩ := ih
    simp only [List.cons_append,pack,List.length_cons,List.length_append,checks]
    constructor <;> omega

theorem reverse_prices (us : List (State b)) :
    (pack us.reverse).length = (pack us).length ∧ checks us.reverse = checks us := by
  induction us with
  | nil => exact ⟨rfl,rfl⟩
  | cons u us ih =>
    obtain ⟨a,c⟩ := ih
    obtain ⟨x,y⟩ := append_prices us.reverse [u]
    rw [List.reverse_cons]
    simp only [pack,List.length_cons,List.length_append,List.length_nil,checks] at x y ⊢
    constructor <;> omega

def outbound (b : ℕ) (xs : List Bool) (ok : Prefix b xs) : Pass Unit :=
  passOnce (fun _ a => a) () xs ok []

theorem outbound_ok (b : ℕ) (xs : List Bool) (ok : Prefix b xs) :
    Prefix b (outbound b xs ok).tape := by
  have witness := ok
  obtain ⟨us,tail,eq⟩ := witness
  exact ⟨us.reverse,[],congrArg Pass.tape
    (passOnce_eq (fun _ a => a) () us tail xs ok eq [])⟩

/-- Read the temporary stack in reverse row order. In this pass
apply the action and reconstruct the original stack above its
own suffix. The first pass has no row-dependent action. -/
def rewind (step : State b → α → α) (a : α) (xs : List Bool) (ok : Prefix b xs) :
    Tally (α × List Bool) :=
  let r := outbound b xs ok
  let z := passOnce step a r.tape (outbound_ok b xs ok) r.rest
  ⟨(z.value,z.tape),0,r.traffic+z.traffic,r.control+z.control⟩

theorem rewind_eq (step : State b → α → α) (a : α) (us : List (State b))
    (tail xs : List Bool) (ok : Prefix b xs) (eq : xs = pack us ++ tail) :
    rewind step a xs ok =
      ⟨(us.foldr step a,xs),0,4*(pack us).length,2*checks us⟩ := by
  let r := outbound b xs ok
  have first : r = ⟨us.reverse.foldr (fun _ x => x) (),pack us.reverse ++ [],tail,
      2*(pack us).length,checks us⟩ :=
    passOnce_eq (fun _ x => x) () us tail xs ok eq []
  have second := passOnce_eq step a us.reverse [] r.tape (outbound_ok b xs ok)
    (congrArg Pass.tape first) r.rest
  let z := passOnce step a r.tape (outbound_ok b xs ok) r.rest
  change Tally.mk (z.value,z.tape) 0 (r.traffic+z.traffic) (r.control+z.control) = _
  unfold z
  rw [second,first]
  obtain ⟨bits,tests⟩ := reverse_prices us
  simp only [List.reverse_reverse,bits,tests,← eq]
  congr 1 <;> omega

theorem rewind_tape (step : State b → α → α) (a : α) (xs : List Bool) (ok : Prefix b xs) :
    (rewind step a xs ok).value.2 = xs := by
  have witness := ok
  obtain ⟨us,tail,eq⟩ := witness
  rw [rewind_eq step a us tail xs ok eq]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.append_prices
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.reverse_prices
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.outbound_ok
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.rewind_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.rewind_tape
