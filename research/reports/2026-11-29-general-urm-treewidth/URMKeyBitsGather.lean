import URMKeyBitsScan

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits
open Routing URMChoice Assembly
variable {b n m : ℕ} {V : Type}

def bitGather (s : Book V n m) (xs : Jobs (State b) V m) :=
  letI : DecidableEq (State b) := bitDecider b
  gather s xs

theorem bitGather_eq (s : Book V n m) (xs : Jobs (State b) V m) :
    bitGather s xs = gather s xs := by
  exact congrArg (fun d : DecidableEq (State b) =>
    letI := d
    gather s xs) (decider_eq b)

/-- Trace the ordered keys of the actual suffix table at each
insertion. This counter describes one traversal, with each suffix
table available from the recursive call of the right fold. -/
def gatherGates (s : Book V n m) : Jobs (State b) V m → ℕ
  | [] => 0
  | (k,_)::xs => gatherGates s xs + scanGates k ((bitGather s xs).rows.map Prod.fst)

theorem gatherGates_eq {s : Book V n m}
    {xs : Jobs (State b) V m} {ys : Blocks (State b) V m} {rs : Rows (State b) (Word m)}
    (g : Pairs (Ready s 2) xs ys) (a : Aligned ys rs) :
    gatherGates s xs = collectGates rs := by
  induction g generalizing rs with
  | nil =>
    cases rs with
    | nil => rfl
    | cons => simp [Aligned] at a
  | @cons k j z us vs ready tail ih =>
    cases rs with
    | nil => simp [Aligned] at a
    | cons p ps =>
      obtain ⟨i,v⟩ := p
      simp only [Aligned,List.map_cons,List.cons.injEq] at a
      obtain ⟨eq,rest⟩ := a
      subst i
      have align : Aligned vs ps := rest
      have rows := (gather_spec tail align).2.2.1
      have keys : (gather s us).rows.map Prod.fst = (collect ps).map Prod.fst :=
        (paired_keys rows).trans (aligned_group align)
      rw [gatherGates,collectGates,bitGather_eq,keys,ih align]

theorem gather_bound {s : Book V n m}
    {xs : Jobs (State b) V m} {ys : Blocks (State b) V m} {rs : Rows (State b) (Word m)}
    (g : Pairs (Ready s 2) xs ys) (a : Aligned ys rs) (h : Sound rs) :
    gatherGates s xs ≤ (bitGather s xs).tests * gateLimit b := by
  rw [gatherGates_eq g a,bitGather_eq,(gather_spec g a).2.2.2]
  exact collect_bound rs h

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.bitGather_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.gatherGates_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.gather_bound
