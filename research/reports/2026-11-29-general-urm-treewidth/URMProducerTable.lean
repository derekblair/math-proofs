import URMProducerSelect

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
open KeyBits KeyBits.Canon URMChoice

variable {b m : ℕ} {R : Type} [CommRing R]

/-- A first hit keeps the whole suffix. No register or coefficient is
needed in the table that drives generation of the parent groups. -/
def remember (u : State b) : List (State b) → Output (List (State b))
  | [] => ⟨[u],0⟩
  | v::vs =>
    let h := equalKey u v
    if h.value then ⟨v::vs,h.gates⟩ else
      let a := remember u vs
      ⟨v::a.value,a.gates+h.gates⟩

theorem remember_spec (u : State b) (x : Value R) (xs : Rows (State b) R) :
    remember u (xs.map Prod.fst) =
      ⟨(put u x xs).map Prod.fst,scanGates u (xs.map Prod.fst)⟩ := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨v,y⟩ := p
    by_cases e : u = v
    · have hit := (equalKey_iff u v).mpr e
      simp only [List.map_cons,remember,scanGates,put,if_pos e,if_pos hit]
    · have miss : (equalKey u v).value ≠ true := fun h => e ((equalKey_iff u v).mp h)
      simp only [List.map_cons,remember,scanGates,put,if_neg e,if_neg miss,ih]

def distinctRows : List (State b) → Output (List (State b))
  | [] => ⟨[],0⟩
  | u::us =>
    let a := distinctRows us
    let k := representative u
    let z := remember k.value a.value
    ⟨z.value,a.gates+k.gates+z.gates⟩

theorem distinct_spec (xs : Rows (State b) R) :
    let ys := mapKeys labelOf xs
    distinctRows (xs.map Prod.fst) =
      ⟨(collect ys).map Prod.fst,charge ys costOf + collectGates ys⟩ := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨u,x⟩ := p
    have cons : mapKeys labelOf ((u,x)::ps) = (labelOf u,x)::mapKeys labelOf ps := rfl
    simp only [cons,List.map_cons,distinctRows,ih,representative_spec,collect,collectGates,
      remember_spec (labelOf u) x,charge,List.sum_cons]
    <;> congr 1 <;> omega

def rawStates (m : ℕ) (tree : Tree b) :=
  (rawRows (base m : Word m) tree).map Prod.fst

theorem raw_payloads (m : ℕ) (tree : Tree b) :
    (rawStates m tree).map payload = rawInput m tree := by
  simp only [rawStates,rawInput,List.map_map,Function.comp_def]

def keys (m : ℕ) (c : Tree b) := (table (compile (base m : Word m) c)).map Prod.fst

theorem distinct_raw (m : ℕ) (tree : Tree b) :
    distinctRows (rawStates m tree) =
      ⟨keys m tree,localCost m tree⟩ := by
  simp only [keys,rawStates,distinct_spec,incoming_labels,table_incoming,localCost,
    nodeCost,incoming_gates,nodeGates]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.remember_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.distinct_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.raw_payloads
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.distinct_raw
