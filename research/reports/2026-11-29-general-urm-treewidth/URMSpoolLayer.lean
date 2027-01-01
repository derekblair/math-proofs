import URMSpoolArchive

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
open Linker Linker.Template Linker.Producer
variable {b : ℕ}

theorem leaf_ready (b w n m : ℕ) :
    Handles (seedField w n m) (layer m (.empty : Tree b)
      (fixedSeeds w n (m := m) [(key (initial b),0,1)]))
      (emitFixed w n (m := m) (⟨0,0,initial b⟩,0,1)) := by
  rw [← start_layer]
  exact emitFixed_spec w n (m := m) (⟨0,0,initial b⟩,0,1)

theorem add_ready (w n m : ℕ) (x : Fin b) (t : Tree b) (s : Source (keys m t)) :
    Handles (series (seedField w n m))
      (layer m (.add x t) ((keys m t).map fun u => fixedSeeds w n (m := m) (introduce x u)))
      (single s (rows_good m t) (emitAdd w n m x)) := by
  rw [← add_layer]
  exact single_spec s (rows_good m t) _ _ (emitAdd_spec w n m x)

theorem forget_ready (w n m : ℕ) (x : Fin b) (t : Tree b) (s : Source (keys m t)) :
    Handles (series (seedField w n m))
      (layer m (.drop x t) ((keys m t).map fun u => fixedSeeds w n (m := m) (forget x u)))
      (single s (rows_good m t) (emitForget w n m x)) := by
  rw [← drop_layer]
  exact single_spec s (rows_good m t) _ _ (emitForget_spec w n m x)

theorem edge_ready {w : ℕ} (n m : ℕ) (e : Bus w) (x y : Fin b) (t : Tree b)
    (s : Source (keys m t)) :
    Handles (series (seedField w n m))
      (layer m (.edge x y false true 0 t) ((keys m t).map (edgeSeeds n m e x y)))
      (single s (rows_good m t) (decideEdge n m e x y)) := by
  rw [← edge_layer]
  exact single_spec s (rows_good m t) _ _ (decideEdge_spec n m e x y)

theorem join_ready (w n m : ℕ) (l r : Tree b) (s : Source (keys m l)) (d : Source (keys m r)) :
    Handles (series (series (seedField w n m)))
      (layer m (.join l r) ((keys m l).map fun u =>
        (keys m r).map fun v => fixedSeeds w n (m := m) (Program.join u v)))
      (cross s d (rows_good m l) (rows_good m r) (emitJoin w n m)) := by
  rw [← join_layer]
  exact cross_spec s d (rows_good m l) (rows_good m r) _ _ (emitJoin_spec w n m)

/-- Forget the write annotation only. The raw word reader still
uses the actual pile produced by the reversal. -/
def collect (b : ℕ) (bits : List Bool) :=
  (TableTape.Raw.stack b (bits,0)).value.value.value

theorem collect_spec (m : ℕ) (t : Tree b) (bits : List Bool)
    (eq : bits = (TableTape.pile (rawStates m t) [false]).1) :
    collect b bits = (TableTape.packed (keys m t)).val := by
  subst bits
  change (TableTape.Raw.stack b (TableTape.pile (rawStates m t) [false])).value.value.value = _
  rw [TableTape.Raw.stack_raw]
  change (TableTape.gatherTape (rawStates m t)).value = _
  rw [(TableTape.gather_eq _).1,distinct_raw] <;> rfl

/-- The reference tree and the script index only the proof fields. -/
structure Built (m : ℕ) (t : Tree b) (a : Archive) (data : List Bool) where
  rows : Source (keys m t)
  archive : Archive
  added : Adds a data archive

def complete {α : Type} {p : Codec α} {ys : List α} {a d : Archive}
    {prior data : List Bool} (m : ℕ) (t : Tree b)
    (past : Adds a prior d) (f : Bank → Bank)
    (fits : Handles p (layer m t ys) f)
    (order : prior ++ ((series (payloadField b)).write (rawInput m t) ++
      (series p).write ys) = data) : Built m t a data :=
  let z := settle d (f fresh) []
  have h := finish_spec (p := p) (xs := rawStates m t) (ys := ys) (f := f) fits d []
  ⟨keepSource (collect b z.1) (collect_spec m t z.1 h.1),z.2,by
    rw [← order,← raw_payloads]
    exact join_adds past h.2⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.leaf_ready
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.add_ready
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.forget_ready
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.edge_ready
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.join_ready
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.collect_spec
