import URMCanonInsert

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
open Assembly Routing URMChoice
variable {b n m : ℕ} {V : Type}

/-- Input records carry the two dimensions as metadata. Their
payloads may contain arbitrary bits. -/
structure Payload (b : ℕ) where
  privateCount : ℕ
  edgeCount : ℕ
  bits : Bus (rowWidth b privateCount edgeCount)

def payload (u : State b) : Payload b :=
  ⟨u.1,u.2.1,(rowField b u.1 u.2.1).bits u.2.2⟩

def render (p : Payload b) := writeKey b p.privateCount p.edgeCount p.bits

def labelOf (u : State b) : State b := key u.2.2
def costOf (u : State b) := price b u.1 u.2.1

theorem render_spec (u : State b) :
    render (payload u) = ⟨encodeKey (labelOf u),costOf (labelOf u)⟩ :=
  writeKey_spec u.2.2

def mapKeys {A B C : Type} (f : A → B) (xs : List (A × C)) :=
  xs.map fun p => (f p.1,p.2)

/-- Accept raw fields before canonicalization. All repeated keys
remain separate jobs until their right-to-left insertion. -/
def runJobs (s : Book V n m) :
    Jobs (Payload b) V m → Output (Batch (List Bool) V n m)
  | [] => ⟨⟨s,[],0⟩,0⟩
  | (p,j)::xs =>
    let a := runJobs s xs
    let z := send a.value.book j
    let k := render p
    let d := insertBits z.1 k.value z.2 a.value.rows
    ⟨⟨d.value.book,d.value.rows,a.value.tests+d.value.tests⟩,a.gates+k.gates+d.gates⟩

def costList (xs : List (State b)) := (xs.map costOf).sum

theorem runJobs_spec (s : Book V n m) (xs : Jobs (State b) V m) :
    let ys := mapKeys labelOf xs
    runJobs s (mapKeys payload xs) =
      ⟨storedBatch (gather s ys),costList (ys.map Prod.fst) + gatherGates s ys⟩ := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨u,j⟩ := p
    have cons {A : Type} (f : State b → A) :
        mapKeys f ((u,j)::ps) = (f u,j)::mapKeys f ps := rfl
    simp only [cons,runJobs,ih,render_spec,storedBatch,insertBits_spec,gather,gatherGates,
      bitGather_eq,costList,List.map_cons,List.sum_cons]
    congr 1 <;> ring

/-- Transfer the counters to the unrestricted incoming list, which
already has a node and schedule bound. Only ordered key alignment
is used here. -/
theorem runJobs_aligned (s : Book V n m) (xs : Jobs (State b) V m)
    {ys : Blocks (State b) V m} {rs : Rows (State b) (Word m)}
    (g : Pairs (Ready s 2) (mapKeys labelOf xs) ys) (a : Aligned ys rs) :
    (runJobs s (mapKeys payload xs)).gates =
      charge rs costOf + collectGates rs := by
  have eq : (mapKeys labelOf xs).map Prod.fst = rs.map Prod.fst := (paired_keys g).trans a
  simp only [runJobs_spec,gatherGates_eq g a,eq,costList,List.map_map,charge,Function.comp_def]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.render_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.runJobs_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.runJobs_aligned
