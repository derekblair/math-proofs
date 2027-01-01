import URMCanonIncoming

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
open Assembly URMChoice
variable {b n m : ℕ} {V : Type}

/-- The key producer and the operation producer can be separate.
Zip is exact here because the two lists agree position by position
after applying the semantic key map. -/
theorem zip_labels {C A : Type} {rs : List (State b × C)} {xs : List (State b × A)}
    (h : (mapKeys labelOf rs).map Prod.fst = xs.map Prod.fst) :
    mapKeys labelOf (List.zip (rs.map Prod.fst) (xs.map Prod.snd)) = xs := by
  induction rs generalizing xs with
  | nil => cases xs <;> simp_all [mapKeys]
  | cons r rs ih =>
    cases xs with
    | nil => simp [mapKeys] at h
    | cons x xs =>
      obtain ⟨k,v⟩ := x
      have eq : labelOf r.1 :: (mapKeys labelOf rs).map Prod.fst =
          k :: xs.map Prod.fst := h
      obtain ⟨head,tail⟩ := List.cons.inj eq
      change (labelOf r.1,v)::mapKeys labelOf (List.zip (rs.map Prod.fst) (xs.map Prod.snd)) =
        (k,v)::xs
      rw [head,ih tail]

def runNode (s : Book V n m) (t : Tree b) (ops : List (Job V m)) :=
  let rs := rawRows (base m : Word m) t
  runJobs s (mapKeys payload (List.zip (rs.map Prod.fst) ops))

/-- Under the same ordered job alignment as Assembly.finish_spec,
recover the complete book, references, comparison count and gates.
The operation input has no keys. -/
theorem runNode_spec (s : Book V n m) (t : Tree b)
    {xs : Jobs (State b) V m} {ys : Blocks (State b) V m}
    (g : Pairs (Ready s 2) xs ys)
    (a : Aligned ys (incoming (compile (base m : Word m) t))) :
    let rs := incoming (compile (base m : Word m) t)
    runNode s t (xs.map Prod.snd) =
      ⟨storedBatch (gather s xs),charge rs costOf + collectGates rs⟩ := by
  let X := (base m : Word m)
  have keys : xs.map Prod.fst = (incoming (compile X t)).map Prod.fst := (paired_keys g).trans a
  have h : (mapKeys labelOf (rawRows X t)).map Prod.fst = xs.map Prod.fst := by
    rw [incoming_labels,keys]
  have zip := zip_labels h
  have cost : costList (xs.map Prod.fst) = charge (incoming (compile X t)) costOf := by
    rw [keys]
    simp only [costList,charge,List.map_map,Function.comp_def]
  unfold X at zip cost
  simp only [runNode,runJobs_spec,zip,cost,gatherGates_eq g a]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.zip_labels
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.runNode_spec
