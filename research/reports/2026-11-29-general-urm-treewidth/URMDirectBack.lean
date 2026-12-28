import URMDirectKey

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
open KeyBits TableTape Sequential.Serial.Memory
variable {b : ℕ} {α : Type}

/-- A return pass with the same transfers as Frame.turn. A
callback gets the validity proof for its own deposited key. -/
def returning (step : Key b → α → α) :
    (bs xs : List Bool) → bs = Sequential.Serial.Memory.Frame.marks b → Child.Valid b xs →
    List Bool → α → ℕ → Frame.Pass α
  | bs, [], _, _, dst, z, p => ⟨z,bs,dst,[],p⟩
  | bs, false::xs, _, _, dst, z, p => ⟨z,bs,dst,xs,p⟩
  | bs, true::xs, size, ok, dst, z, p =>
    let y := Frame.invoke bs xs
    let h := advance bs xs size ok
    returning step y.1 y.2.rest h.2.1 h.2.2
      (Sequential.emit dst (true::y.2.copy)).1 (step ⟨y.2.key,h.1⟩ z) (p+y.2.cost)
termination_by _ xs _ _ _ _ _ => xs.length
decreasing_by exact Frame.invoke_shorter bs xs

theorem returning_eq (step : Key b → α → α) (spec : State b → α → α)
    (same : ∀ k, step k = spec (row k))
    (us : List (State b)) (tail bs xs : List Bool) (size : bs = Sequential.Serial.Memory.Frame.marks b)
    (ok : Child.Valid b xs) (eq : xs = TableTape.pack us ++ tail) (good : ∀ u ∈ us, Good u)
    (vs : List (State b)) (s : List Bool) (z : α) (p : ℕ) :
    returning step bs xs size ok (TableTape.pack vs ++ s) z p =
      ⟨us.reverse.foldr spec z,Sequential.Serial.Memory.Frame.marks b,TableTape.pack (us.reverse ++ vs) ++ s,
        tail,p+Frame.rawCost us⟩ := by
  induction us generalizing bs xs vs z p with
  | nil =>
    change xs = false::tail at eq
    subst xs
    subst bs
    rw [returning] <;> rfl
  | cons u us ih =>
    rw [TableTape.pack,List.cons_append,List.append_assoc] at eq
    subst xs
    let rest := TableTape.pack us ++ tail
    let src := encodeKey u ++ rest
    let y := Frame.invoke bs src
    have h := advance bs src size ok
    have read : y = (Sequential.Serial.Memory.Frame.marks b,⟨encodeKey u,encodeKey u,rest,Frame.payment u⟩) := by
      unfold y src
      rw [size,Frame.invoke_key u (Child.label_good u (good u (by simp)))]
    have suffix : y.2.rest = rest := by rw [read]
    have key : y.2.key = encodeKey u := by rw [read]
    have send : step ⟨y.2.key,h.1⟩ = spec u :=
      (same _).trans (congrArg spec (row_eq ⟨y.2.key,h.1⟩ u key))
    have out : (Sequential.emit (TableTape.pack vs ++ s) (true::y.2.copy)).1 =
        TableTape.pack (u::vs) ++ s := by
      simp only [read,Sequential.emit_spec,TableTape.pack,List.cons_append,List.append_assoc]
    rw [returning]
    change returning step y.1 y.2.rest h.2.1 h.2.2
      (Sequential.emit (TableTape.pack vs ++ s) (true::y.2.copy)).1
      (step ⟨y.2.key,h.1⟩ z) (p+y.2.cost) = _
    rw [out,send,ih (bs := y.1) (xs := y.2.rest) (vs := u::vs) h.2.1 h.2.2 suffix
      (fun v hv => good v (List.mem_cons_of_mem _ hv))]
    simp only [read,List.reverse_cons,List.foldr_append,List.foldr_cons,List.foldr_nil,
      List.append_assoc,List.singleton_append,Frame.rawCost,List.map_cons,List.sum_cons,add_assoc]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.returning_eq
