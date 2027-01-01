import URMTableRewind
import URMTableRelay

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child
open KeyBits KeyBits.Canon Linker.Template Sequential
variable {b : ℕ} {α : Type}

/-- A mere table prefix need not have bounded dimensions. The producer's
stronger invariant is used only as a proof, never as a list of instructions. -/
def Valid (b : ℕ) (xs : List Bool) :=
  ∃ (us : List (State b)) (tail : List Bool), xs = pack us ++ tail ∧ ∀ u ∈ us, Good u

theorem label_good (u : State b) (h : Good u) : Good (labelOf u) := by
  have same : labelOf u = u := by
    unfold labelOf key
    rw [h.2.2.2]
  rw [same]
  exact h

theorem relay_fst (xs : List Bool) (ok : Valid b (true::xs)) :
    (Raw.relay b xs).1 = Raw.fetch b xs := by
  obtain ⟨us,tail,eq,good⟩ := ok
  cases us with
  | nil => simp [pack] at eq
  | cons u us =>
    rw [pack,List.cons_append,List.append_assoc] at eq
    rw [(List.cons.inj eq).2,Raw.relay_key u (good u (by simp))]

theorem fetch_valid (xs : List Bool) (ok : Valid b (true::xs)) :
    HasRow (Raw.relay b xs).1.value.value ∧ Valid b (Raw.relay b xs).1.value.rest := by
  rw [relay_fst xs ok]
  obtain ⟨us,tail,eq,good⟩ := ok
  cases us with
  | nil => simp [pack] at eq
  | cons u us =>
    rw [pack,List.cons_append,List.append_assoc] at eq
    rw [(List.cons.inj eq).2,Raw.fetch_key u (label_good u (good u (by simp)))]
    exact ⟨⟨u,rfl⟩,us,tail,rfl,fun v hv => good v (List.mem_cons_of_mem _ hv)⟩

/-- Move a marked row to the opposite stack. Keep the existing transfer
and tag counters inside the pass and charge the adders and carries outside. -/
def move (b : ℕ) (step : State b → α → α) :
    (xs : List Bool) → Valid b xs → α → List Bool → ℕ → ℕ → ℕ → ℕ → Raw.Meter (Pass α)
  | [], _, a, dst, bits, tests, g, c => ⟨⟨a,dst,[],bits+1,tests⟩,g,c⟩
  | false::xs, _, a, dst, bits, tests, g, c => ⟨⟨a,dst,xs,bits+2,tests+1⟩,g,c⟩
  | true::xs, ok, a, dst, bits, tests, g, c =>
    let row := Raw.relay b xs
    let z := row.1
    let h := z.value
    let valid := fetch_valid xs ok
    let w := emit dst (true::row.2)
    move b step h.rest valid.2 (step (asState h.value valid.1) a) w.1
      (bits+(h.reads+1)+w.2) (tests+tagChecks h.value+1) (g+z.gates) (c+z.tests)
termination_by xs _ _ _ _ _ _ _ => xs.length
decreasing_by
  change (Raw.relay b xs).1.value.rest.length < (true::xs).length
  rw [relay_fst xs ok]
  exact Raw.fetch_shorter b xs

theorem move_eq (step : State b → α → α) (us : List (State b)) (tail xs : List Bool)
    (ok : Valid b xs) (eq : xs = pack us ++ tail) (good : ∀ u ∈ us, Good u)
    (a : α) (vs : List (State b)) (s : List Bool) (bits tests g c : ℕ) :
    move b step xs ok a (pack vs ++ s) bits tests g c =
      ⟨⟨us.reverse.foldr step a,pack (us.reverse ++ vs) ++ s,tail,
        bits+2*(pack us).length,tests+checks us⟩,
        g+(us.map Raw.gates).sum,c+(us.map Raw.carries).sum⟩ := by
  induction us generalizing xs a vs bits tests g c with
  | nil =>
    change xs = false::tail at eq
    subst xs
    rw [move] <;> rfl
  | cons u us ih =>
    rw [pack,List.cons_append,List.append_assoc] at eq
    subst xs
    let rest := pack us ++ tail
    let body := encodeKey u ++ rest
    let z := (Raw.relay b body).1
    let h := z.value
    have valid := fetch_valid body ok
    have read := (relay_fst body ok).trans (Raw.fetch_key u (label_good u (good u (by simp))) rest)
    have copied : (Raw.relay b body).2 = encodeKey u :=
      congrArg Prod.snd (Raw.relay_key u (good u (by simp)) rest)
    have gates : z.gates = Raw.gates u := congrArg Raw.Meter.gates read
    have carries : z.tests = Raw.carries u := congrArg Raw.Meter.tests read
    have value : h.value = payload u := congrArg Readout.value (congrArg Raw.Meter.value read)
    have head := asState_eq h.value valid.1 u value
    have suffix : h.rest = rest := congrArg Readout.rest (congrArg Raw.Meter.value read)
    have count : h.reads = (encodeKey u).length := congrArg Readout.reads (congrArg Raw.Meter.value read)
    have write : emit (pack vs ++ s) (true::(Raw.relay b body).2) =
        (pack (u::vs) ++ s,(encodeKey u).length+1) := by
      rw [copied,emit_spec,pack,List.cons_append,List.cons_append,List.append_assoc] <;> rfl
    rw [move]
    change move b step h.rest valid.2 (step (asState h.value valid.1) a)
      (emit (pack vs ++ s) (true::(Raw.relay b body).2)).1
      (bits+(h.reads+1)+(emit (pack vs ++ s) (true::(Raw.relay b body).2)).2)
      (tests+tagChecks h.value+1) (g+z.gates) (c+z.tests) = _
    rw [head,write,count,gates,carries]
    rw [ih (xs := h.rest) (a := step u a) (vs := u::vs) valid.2 suffix
      (fun v hv => good v (List.mem_cons_of_mem _ hv))]
    simp only [value,List.reverse_cons,List.foldr_append,List.foldr_cons,List.foldr_nil,
      List.append_assoc,List.singleton_append,pack,List.length_cons,List.length_append,checks,
      List.map_cons,List.sum_cons,add_assoc]
    congr 2 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child.label_good
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child.relay_fst
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child.fetch_valid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child.move_eq
