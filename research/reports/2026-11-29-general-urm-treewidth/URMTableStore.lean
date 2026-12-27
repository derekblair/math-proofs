import URMTablePairs

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Linker Linker.Producer KeyBits.Canon
variable {α : Type} {b w n m : ℕ}

namespace TableTape

/-- Only the tape survives at run time. Its prefix guarantee lives in
Prop and supplies the bounds required by the endpoint decoder. -/
abbrev Store (b : ℕ) := {s : List Bool // Prefix b s}

def packed (xs : List (State b)) : Store b :=
  ⟨pack xs, xs, [], (List.append_nil _).symm⟩

def publish (xs : List (State b)) : Tally (Store b) :=
  let a := gatherTape xs
  let ok : Prefix b a.value :=
    ⟨(distinctRows xs).value,[],(gather_eq xs).1.trans (List.append_nil _).symm⟩
  ⟨⟨a.value,ok⟩,a.gates,a.traffic,a.control⟩

theorem publish_eq (xs : List (State b)) :
    (publish xs).value = packed (distinctRows xs).value ∧
    (publish xs).gates = (distinctRows xs).gates :=
  ⟨Subtype.ext (gather_eq xs).1,(gather_eq xs).2⟩

/-- Each invocation starts on the same persistent tape. In particular
a second right scan needs no copy operation on a typed row list. -/
def readStore (s : Store b) (step : State b → Tally (BranchGroup b α)) :
    Tally (BranchGroup b (List α)) :=
  let a := scan b (prependBatch step) (emptyBatch b α) s.val s.property
  extra a.reads a.control a.value

theorem readStore_eq (xs : List (State b)) (step : State b → Tally (BranchGroup b α)) :
    readStore (packed xs) step = extra (pack xs).length (checks xs) (batches xs step) := by
  have h := scan_eq (prependBatch step) (emptyBatch b α) xs [] (packed xs).val
    (packed xs).property (List.append_nil _).symm
  simp only [readStore,h,fold_batches]

theorem readStore_value (xs : List (State b)) (step : State b → Tally (BranchGroup b α)) :
    (readStore (packed xs) step).value = across xs (fun x => (step x).value) := by
  simp only [readStore_eq,extra,batches_value]

theorem readStore_pair (xs ys : List (State b))
    (step : State b → State b → Tally (BranchGroup b α)) :
    (readStore (packed xs) fun x => readStore (packed ys) (step x)) =
      extra ((pack xs).length + xs.length * (pack ys).length)
        (checks xs + xs.length * checks ys)
        (batches xs fun x => batches ys (step x)) := by
  simp only [readStore_eq]
  rw [extra_per_row xs (fun x => batches ys (step x)) (pack ys).length (checks ys)]
  simp only [extra,Nat.add_assoc]

theorem readStore_bound (xs : List (State b)) (step : State b → Tally (BranchGroup b α))
    {inner : ℕ} (good : ∀ x ∈ xs, Good x) (len : xs.length ≤ states b)
    (ok : ∀ x, Good x → Scanned inner (step x)) :
    Scanned (positions b inner) (readStore (packed xs) step) := by
  have h := scanBatches_bound xs step good len ok
  rw [one_scan] at h
  rw [readStore_eq]
  simp only [Scanned,ScanBudget,extra,roundTrip] at h ⊢
  exact ⟨h.1,(Nat.add_le_add_right (Nat.le_add_right _ _) _).trans h.2.1,h.2.2⟩

def layerLimit (b : ℕ) := nodeLimit b + collectionLimit b

end TableTape

/-- The child interface passes no list of representative states. -/
structure Compiled (b w n m : ℕ) where
  rows : TableTape.Store b
  data : Script b w n m
  gates : ℕ
  visits : ℕ

def storedResult (a : Generated b w n m) : Compiled b w n m :=
  ⟨TableTape.packed a.rows,a.data,a.gates,a.visits⟩

def close (gates visits extra bits control : ℕ) (gs : Tally (BranchGroup b α))
    (make : List (Payload b) → α → Script b w n m) : Tally (Compiled b w n m) :=
  let g := gs.value
  let a := TableTape.publish g.states
  ⟨⟨a.value,make (g.states.map payload) g.actions,gates+a.gates,visits+g.visits⟩,
    extra+gs.gates,bits+gs.traffic+a.traffic,control+gs.control+a.control⟩

theorem close_eq (gates visits extra bits control : ℕ) (gs : Tally (BranchGroup b α))
    (make : List (Payload b) → α → Script b w n m) :
    (close gates visits extra bits control gs make).value =
      storedResult (closeNode gates visits gs.value make) := by
  obtain ⟨data,cost⟩ := TableTape.publish_eq gs.value.states
  simp only [close,storedResult,closeNode,data,cost]

def Bounded (slots : ℕ) (z : Tally (Compiled b w n m)) :=
  ScanBudget b slots z.value.visits z.gates z.traffic z.control

theorem close_bound (tree : Tree b) {gates visits extra bits control slots : ℕ}
    {gs : Tally (BranchGroup b α)} {make : List (Payload b) → α → Script b w n m}
    (prev : ScanBudget b slots visits extra bits control)
    (next : Scanned (TableTape.nodeLimit b) gs)
    (raw : gs.value.states = rawStates m tree) :
    Bounded (slots+TableTape.layerLimit b) (close gates visits extra bits control gs make) := by
  unfold Scanned at next
  have base := ScanBudget.add prev next
  have cost := TableTape.collection_bound_raw m tree
  rw [← raw] at cost
  obtain ⟨bitsCost,testCost⟩ := cost
  simp only [Bounded,close,TableTape.publish,TableTape.layerLimit,ScanBudget,add_mul] at base ⊢
  obtain ⟨g,t,c⟩ := base
  exact ⟨g,by omega,by omega⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.publish_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.readStore_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.readStore_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.readStore_pair
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.readStore_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.close_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.close_bound
