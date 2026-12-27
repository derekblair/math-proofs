import URMProducerTree

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
open URMTreewidth Dense KeyBits

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ}

/-- Put only the used slot numbers and the unsorted endpoint words
on the structural input. No state of either child has been computed. -/
def outline : NiceTD V → (V → Fin (t+1)) → Outline (t+1) (vertexLog V)
  | .leaf, _ => .leaf
  | .introV v c, f => .add (f v) (outline c f)
  | .forgetV v c, f =>
    let g := Program.restore (c.bag.erase v) f v
    .drop (g v) (outline c g)
  | .introE u v c, f => .edge (f u) (f v) (twoWords (u,v)) (outline c f)
  | .join l r, f => .join (outline l f) (outline r f)

theorem tree_eq (td : NiceTD V) (f : V → Fin (t+1)) :
    openTree (outline td f) = schedule (unrestricted V) td f := by
  induction td generalizing f <;>
    simp_all [outline,openTree,schedule,unrestricted]

theorem pairs_eq (td : NiceTD V) (f : V → Fin (t+1)) :
    pairs (outline td f) = (endpoints td).map twoWords := by
  induction td generalizing f <;>
    simp_all only [outline,pairs,endpoints,List.map_nil,List.map_cons,List.map_append]

theorem outline_keys (m : ℕ) (td : NiceTD V) (f : V → Fin (t+1)) :
    keys m (openTree (outline td f)) = labels m td f := by
  rw [tree_eq] <;> rfl

theorem description_eq (n m : ℕ) (td : NiceTD V) (f : V → Fin (t+1)) :
    description n m (outline td f) = script (edgeCode V) n m td f := by
  induction td generalizing f with
  | leaf => rfl
  | introV v c ih =>
    simp only [outline,description,script,ih,schedule,outline_keys,tree_eq] <;> rfl
  | forgetV v c ih =>
    simp only [outline,description,script,ih,schedule,outline_keys,tree_eq] <;> rfl
  | introE u v c ih =>
    have req : decide (s(u,v) ∈ (unrestricted V).required) = false := by simp [unrestricted]
    have allow : decide (s(u,v) ∈ (unrestricted V).allowed) = true := by simp [unrestricted]
    simp only [outline,description,script,ih,schedule,req,allow,outline_keys,tree_eq,
      twoWords,orient_value] <;> rfl
  | join l r il ir =>
    simp only [outline,description,script,il,ir,schedule,outline_keys,tree_eq] <;> rfl

/-- Ordered keys, full script and both counters at every subtree,
including the keys used to form the parent Cartesian product. -/
theorem schedule_spec (n m : ℕ) (td : NiceTD V) (f : V → Fin (t+1)) :
    let u := schedule (unrestricted V) td f
    produceGroups n m (outline td f) =
      ⟨labels m td f,script (edgeCode V) n m td f,
       total (localCost m) u + (endpoints td).length * (12*(vertexLog V+1)),
       total (localVisits (base m : Word m)) u⟩ := by
  rw [groups_spec,outline_keys,description_eq,tree_eq,pairs_eq,List.length_map]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.tree_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.pairs_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.outline_keys
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.description_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.schedule_spec
