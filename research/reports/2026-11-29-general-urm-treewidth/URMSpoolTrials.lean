import URMSpoolGroups

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
open Linker Linker.Template Linker.Producer
open KeyBits.Canon (rawFinish)
variable {b w n m : ℕ} {α β : Type}

def emitFixed (w n : ℕ) (r : ResultRow b m) :=
  deliver r.1 (Seed.fixed (w := w) (loadValue n r.2))

theorem emitFixed_spec (w n : ℕ) (r : ResultRow b m) :
    Acts (seedField w n m) [r.1] (fixedSeeds w n [r]) (emitFixed w n r) :=
  deliver_spec r.1 (Seed.fixed (w := w) (loadValue n r.2))

theorem fixed_fold (w n : ℕ) (trial : α → Output β) (row : β → ResultRow b m)
    (cs : List α) :
    let rs := (cs.map trial).map fun y => row y.value
    Acts (seedField w n m) (rs.map Prod.fst) (fixedSeeds w n rs)
      (fun z => cs.foldr (fun i => emitFixed w n (row (trial i).value)) z) := by
  induction cs with
  | nil => exact idle (seedField w n m)
  | cons i cs ih => exact chain (emitFixed_spec w n (row (trial i).value)) ih

def maybeRow (w n : ℕ) (row : β → ResultRow b m) : Option β → Bank → Bank
  | none => id
  | some y => emitFixed w n (row y)

theorem filter_fold (w n : ℕ) (trial : α → Output (Option β)) (row : β → ResultRow b m)
    (cs : List α) :
    let rs := ((cs.map trial).filterMap Output.value).map row
    Acts (seedField w n m) (rs.map Prod.fst) (fixedSeeds w n rs)
      (fun z => cs.foldr (fun i => maybeRow w n row (trial i).value) z) := by
  induction cs with
  | nil => exact idle (seedField w n m)
  | cons i cs ih =>
    simp only [List.map_cons,List.filterMap_cons,List.foldr_cons]
    cases h : (trial i).value with
    | none => exact ih
    | some y => exact chain (emitFixed_spec w n (row y)) ih

def optionalRow (n : ℕ) (seed : Wires n m → Seed w n m) (factor : Word m)
    (x : Option (URMForestLift.Reduction.Output.Entry b)) (z : Bank) :=
  match x with
  | none => z
  | some y =>
    let r := rawFinish 0 factor y
    deliver r.1 (seed (loadValue n r.2)) z

theorem optionalRow_spec (n : ℕ) (seed : Wires n m → Seed w n m) (factor : Word m)
    (x : Option (URMForestLift.Reduction.Output.Entry b)) :
    let rs := x.toList.map (rawFinish 0 factor)
    Acts (seedField w n m) (rs.map Prod.fst) (rs.map fun r => seed (loadValue n r.2))
      (optionalRow n seed factor x) := by
  cases x with
  | none => exact idle (seedField w n m)
  | some y =>
    let r := rawFinish 0 factor y
    exact deliver_spec r.1 (seed (loadValue n r.2))

def emitForget (w n m : ℕ) (x : Fin b) (u : State b) :=
  optionalRow n (Seed.fixed (w := w)) (1 : Word m) (dropTrial u.2.2 x).value

theorem emitForget_spec (w n m : ℕ) (x : Fin b) (u : State b) :
    Handles (seedField w n m) (dropGroup w n m x u) (emitForget w n m x u) := by
  rw [← show (dropBatch w n m x u).value = dropGroup w n m x u by rw [dropBatch_eq]]
  exact optionalRow_spec n (Seed.fixed (w := w)) (1 : Word m) (dropTrial u.2.2 x).value

/-- The take callback runs first, leaving the skip in front of it
in both description fields. The pile is read in the other order. -/
def decideEdge (n m : ℕ) (e : Bus w) (x y : Fin b) (u : State b) (z : Bank) :=
  let d := optionalRow n (Seed.take e) (-(base m : Word m)) (edgeTrial u.2.2 x y true).value z
  optionalRow n (Seed.skip e) (1 : Word m) (edgeTrial u.2.2 x y false).value d

theorem decideEdge_spec (n m : ℕ) (e : Bus w) (x y : Fin b) (u : State b) :
    Handles (seedField w n m) (edgeGroup n m e x y u) (decideEdge n m e x y u) := by
  rw [← show (edgeBatch n m e x y u).value = edgeGroup n m e x y u by rw [edgeBatch_eq]]
  simp only [Handles,edgeBatch,List.map_append]
  exact chain (optionalRow_spec n (Seed.skip e) (1 : Word m) (edgeTrial u.2.2 x y false).value)
    (optionalRow_spec n (Seed.take e) (-(base m : Word m)) (edgeTrial u.2.2 x y true).value)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.emitFixed_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.fixed_fold
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.filter_fold
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.optionalRow_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.emitForget_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.decideEdge_spec
