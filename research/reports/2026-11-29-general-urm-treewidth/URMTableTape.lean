import URMTableFields
import URMCodeSweep

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
open KeyBits KeyBits.Canon Linker.Template Sequential
variable {b : ℕ}

/-- Prefix each tagged key by a continuation bit. The final stop
distinguishes an empty table from a single row with no payload bits. -/
def pack : List (State b) → List Bool
  | [] => [false]
  | u::us => true :: (encodeKey u ++ pack us)

def Prefix (b : ℕ) (xs : List Bool) :=
  ∃ (us : List (State b)) (tail : List Bool), xs = pack us ++ tail

/-- One branch per marker and per bit of each unary dimension,
including both terminating zeroes. No branching on the fixed fields. -/
def tagChecks (p : Payload b) := (p.privateCount+1) + (p.edgeCount+1)

def checks : List (State b) → ℕ
  | [] => 1
  | u::us => checks us + tagChecks (payload u) + 1

theorem fetch_key (u : State b) (tail : List Bool) :
    (payloadField b).read (encodeKey u ++ tail) =
      ⟨payload u,tail,(encodeKey u).length⟩ :=
  (payloadField b).correct (payload u) tail

/-- The control charge for dimensions equals the actual lengths
read by the two tag loops, with the second starting at the first
reader's remainder. -/
theorem tagChecks_eq (u : State b) (tail : List Bool) :
    tagChecks ((payloadField b).read (encodeKey u ++ tail)).value =
      (readTag (encodeKey u ++ tail)).reads +
        (readTag (readTag (encodeKey u ++ tail)).rest).reads := by
  rw [fetch_key]
  simp only [tagChecks,payload,encodeKey,read_tag]

theorem tag_shorter (xs : List Bool) : (readTag xs).rest.length ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    cases x with
    | false => exact Nat.le_succ _
    | true => exact ih.trans (Nat.le_succ _)

theorem fetch_shorter (b : ℕ) (xs : List Bool) :
    ((payloadField b).read xs).rest.length < (true::xs).length := by
  let a := readTag xs
  let d := readTag a.rest
  exact Nat.lt_succ_of_le ((CodeGen.pull_shorter (rowWidth b a.value d.value) d.rest).trans
    ((tag_shorter a.rest).trans (tag_shorter xs)))

theorem split (xs : List Bool) (ok : Prefix b (true::xs)) :
    HasRow ((payloadField b).read xs).value ∧ Prefix b ((payloadField b).read xs).rest := by
  obtain ⟨us,tail,h⟩ := ok
  cases us with
  | nil => simp [pack] at h
  | cons u us =>
    rw [pack,List.cons_append,List.append_assoc] at h
    rw [(List.cons.inj h).2,fetch_key]
    exact ⟨⟨u,rfl⟩,us,tail,rfl⟩

structure Result (α : Type) where
  value : α
  rest : List Bool
  reads : ℕ
  control : ℕ

variable {α : Type}

/-- Fold directly over the tagged tape. Each fetch reads its own two
tags before choosing the projections. The caller supplies the action
on a row, with no table length or intermediate list of decoded rows. -/
def scan (b : ℕ) (step : State b → α → α) (init : α) :
    (xs : List Bool) → Prefix b xs → Result α
  | [], _ => ⟨init,[],0,0⟩
  | false::xs, _ => ⟨init,xs,1,1⟩
  | true::xs, ok =>
    let h := (payloadField b).read xs
    let valid := split xs ok
    let t := scan b step init h.rest valid.2
    ⟨step (asState h.value valid.1) t.value,t.rest,t.reads+h.reads+1,
      t.control+tagChecks h.value+1⟩
termination_by xs _ => xs.length
decreasing_by exact fetch_shorter b xs

variable (step : State b → α → α) (init : α)

theorem scan_eq (us : List (State b)) (tail xs : List Bool) (ok : Prefix b xs)
    (eq : xs = pack us ++ tail) :
    scan b step init xs ok = ⟨us.foldr step init,tail,(pack us).length,checks us⟩ := by
  induction us generalizing xs with
  | nil =>
    change xs = false::tail at eq
    subst xs
    rw [scan] <;> rfl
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
    have more := ih h.rest good.2 suffix
    rw [scan]
    change Result.mk (step (asState h.value good.1)
      (scan b step init h.rest good.2).value) (scan b step init h.rest good.2).rest
      ((scan b step init h.rest good.2).reads+h.reads+1)
      ((scan b step init h.rest good.2).control+tagChecks h.value+1) = _
    rw [more,head,count,value,pack,checks,List.length_cons,List.length_append,
      Nat.add_comm (encodeKey u).length] <;> rfl

/-- Stage the child table separately from any per-proposal streams.
The correctness proof for the writer supplies only a prefix property. -/
def stage (us : List (State b)) : Tally α :=
  let w := emit [] (pack us)
  let r := scan b step init w.1 ⟨us,[],congrArg Prod.fst (emit_spec [] (pack us))⟩
  ⟨r.value,0,w.2+r.reads,r.control⟩

theorem stage_eq (us : List (State b)) :
    stage step init us = ⟨us.foldr step init,0,(pack us).length+(pack us).length,checks us⟩ := by
  let w := emit [] (pack us)
  have eq : w.1 = pack us ++ [] := congrArg Prod.fst (emit_spec [] (pack us))
  have len : w.2 = (pack us).length := congrArg Prod.snd (emit_spec [] (pack us))
  have read := scan_eq step init us [] w.1 ⟨us,[],eq⟩ eq
  unfold stage
  change Tally.mk (scan b step init w.1 ⟨us,[],eq⟩).value 0
    (w.2+(scan b step init w.1 ⟨us,[],eq⟩).reads) (scan b step init w.1 ⟨us,[],eq⟩).control = _
  rw [read,len]

theorem recover (us : List (State b)) (tail xs : List Bool) (ok : Prefix b xs)
    (eq : xs = pack us ++ tail) :
    scan b List.cons [] xs ok =
      ⟨us,tail,(pack us).length,checks us⟩ := by
  have same : us.foldr List.cons [] = us := by
    clear eq
    induction us with
    | nil => rfl
    | cons u us ih => exact congrArg (List.cons u) ih
  rw [scan_eq List.cons [] us tail xs ok eq,same]

/-- The end of the table is unambiguous even if the suffix is
another table with exactly the same initial rows. -/
theorem prefix_unique (us vs : List (State b)) (xs ys : List Bool)
    (eq : pack us ++ xs = pack vs ++ ys) : us = vs ∧ xs = ys := by
  have ok : Prefix b (pack us ++ xs) := ⟨us,xs,rfl⟩
  have same := (recover us xs _ ok rfl).symm.trans (recover vs ys _ ok eq)
  exact ⟨congrArg Result.value same,congrArg Result.rest same⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.fetch_key
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.tagChecks_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.tag_shorter
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.fetch_shorter
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.split
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.scan_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.stage_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.recover
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.prefix_unique
