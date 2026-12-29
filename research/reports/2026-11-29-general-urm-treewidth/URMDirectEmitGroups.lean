import URMDirectEmitSteps

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry
open Linker Linker.Template Linker.Producer
variable {b : ℕ} {α : Type} {p : Codec α}

/-- The group's action count comes from its specification. Its
writes come from its path, including any nested frames. -/
theorem writes_group {batch : BranchGroup b (List α)} {step : Bank → Bank}
    (fits : Handles p batch step) (ok : Writes step) :
    Writes (fun z => leave (step (enter z))) := by
  intro z
  obtain ⟨c,eq,_⟩ := fits (enter z)
  have stop : (step (enter z)).items = KeyBits.tag batch.actions.length z.items := by
    rw [eq]
    exact ones_stop _ _
  exact Emits.trans (.beginGroup z) (.trans (ok (enter z)) (.endGroup _ _ _ stop))

theorem writes_single {xs : List (State b)} (s : Source xs) (good : ∀ u ∈ xs, Good u)
    (spec : State b → BranchGroup b (List α)) (step : State b → Bank → Bank)
    (fits : ∀ u, Handles p (spec u) (step u)) (ok : ∀ u, Writes (step u)) :
    Writes (single s good step) := by
  intro z
  rw [single,sweep_eq]
  exact writes_fold (grouped step) (fun u => writes_group (fits u) (ok u)) xs z

theorem writes_leaf (b w n m : ℕ) :
    Writes (emitFixed w n (m := m) (⟨0,0,initial b⟩,0,1)) :=
  writes_fixed w n (m := m) (⟨0,0,initial b⟩,0,1)

theorem writes_add (w n m : ℕ) (x : Fin b) (t : Tree b) (s : Source (keys m t)) :
    Writes (single s (rows_good m t) (emitAdd w n m x)) :=
  writes_single s (rows_good m t) (addGroup w n m x) (emitAdd w n m x)
    (emitAdd_spec w n m x) (writes_insert w n m x)

theorem writes_drop (w n m : ℕ) (x : Fin b) (t : Tree b) (s : Source (keys m t)) :
    Writes (single s (rows_good m t) (emitForget w n m x)) :=
  writes_single s (rows_good m t) (dropGroup w n m x) (emitForget w n m x)
    (emitForget_spec w n m x) (fun u =>
      writes_optional n (Seed.fixed (w := w)) (1 : Word m) (dropTrial u.2.2 x).value)

theorem writes_edge {w : ℕ} (n m : ℕ) (e : Bus w) (x y : Fin b) (t : Tree b)
    (s : Source (keys m t)) :
    Writes (single s (rows_good m t) (decideEdge n m e x y)) :=
  writes_single s (rows_good m t) (edgeGroup n m e x y) (decideEdge n m e x y)
    (decideEdge_spec n m e x y) (writes_decisions n m e x y)

/-- A left row encloses a full right scan, including an empty
scan. The right source is the one returned by the preceding pass. -/
theorem writes_join (w n m : ℕ) (l r : Tree b) (s : Source (keys m l)) (d : Source (keys m r)) :
    Writes (cross s d (rows_good m l) (rows_good m r) (emitJoin w n m)) := by
  intro z
  have scan := TableTape.Child.scan_eq (crossStep (rows_good m r) (emitJoin w n m))
    (z,d) (keys m l) [] s.val.val (source_valid s (rows_good m l)) (source_eq s) (rows_good m l)
  simp only [cross,scan,cross_fold]
  apply writes_fold
  intro u
  have fits := single_spec d (rows_good m r) (joinGroup w n m u) (emitJoin w n m u)
    (emitJoin_spec w n m u)
  have ok := writes_single d (rows_good m r) (joinGroup w n m u) (emitJoin w n m u)
    (emitJoin_spec w n m u) (writes_pair w n m u)
  exact writes_group fits ok

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.writes_group
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.writes_single
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.writes_leaf
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.writes_add
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.writes_drop
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.writes_edge
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.writes_join
