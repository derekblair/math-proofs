import URMProducerGroups

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
open KeyBits.Canon URMChoice

variable {b w n m : ℕ}

/-- Run each edge trial once. Preserve whether a successful emission
was a skip or a take even when the two raw states coincide. -/
def edgeGroup (n m : ℕ) (e : Bus w) (x y : Fin b) (u : State b) : BranchGroup b (Actions w n m) :=
  let a := (Edge.branch u.2.2 x y false).toList.map (rawFinish 0 (1 : Word m))
  let d := (Edge.branch u.2.2 x y true).toList.map (rawFinish 0 (-(base m : Word m)))
  ⟨(a ++ d).map Prod.fst,
    (a.map fun p => Seed.skip e (loadValue n p.2)) ++
    (d.map fun p => Seed.take e (loadValue n p.2)),2⟩

theorem edge_group (n m : ℕ) (e : Bus w) (x y : Fin b) (u : State b) :
    edgeGroup n m e x y u =
      ⟨(rawEdge (base m : Word m) x y false true 0 u).map Prod.fst,edgeSeeds n m e x y u,2⟩ := by
  simp only [edgeGroup,rawEdge,Bool.false_eq_true,if_false,if_true,edgeSeeds,
    List.map_map,Function.comp_def,rawFinish]

def keys (m : ℕ) (c : Tree b) := (table (compile (base m : Word m) c)).map Prod.fst

def layer {α : Type} (m : ℕ) (c : Tree b) (a : α) : BranchGroup b α :=
  ⟨rawStates m c,a,localVisits (base m : Word m) c⟩

theorem add_layer (w n m : ℕ) (x : Fin b) (c : Tree b) :
    across (keys m c) (addGroup w n m x) =
      layer m (.add x c) ((keys m c).map fun u => fixedSeeds w n (m := m) (introduce x u)) :=
  across_spec (table (compile (base m : Word m) c)) (addGroup w n m x) (rawIntro x)
    (fun u => fixedSeeds w n (m := m) (introduce x u)) (fun u => introVisits u.2.2) (add_group w n m x)

theorem drop_layer (w n m : ℕ) (x : Fin b) (c : Tree b) :
    across (keys m c) (dropGroup w n m x) =
      layer m (.drop x c) ((keys m c).map fun u => fixedSeeds w n (m := m) (forget x u)) := by
  have h := across_spec (table (compile (base m : Word m) c)) (dropGroup w n m x) (rawForget x)
    (fun u => fixedSeeds w n (m := m) (forget x u)) (fun _ => 1) (drop_group w n m x)
  rw [uniform_visits,one_mul] at h
  exact h

theorem edge_layer (n m : ℕ) (e : Bus w) (x y : Fin b) (c : Tree b) :
    across (keys m c) (edgeGroup n m e x y) =
      layer m (.edge x y false true 0 c) ((keys m c).map (edgeSeeds n m e x y)) := by
  have h := across_spec (table (compile (base m : Word m) c)) (edgeGroup n m e x y)
    (rawEdge (base m : Word m) x y false true 0) (edgeSeeds n m e x y) (fun _ => 2)
    (edge_group n m e x y)
  rw [uniform_visits] at h
  exact h

theorem join_layer (w n m : ℕ) (l r : Tree b) :
    across (keys m l) (fun u => across (keys m r) (joinGroup w n m u)) =
      layer m (.join l r) ((keys m l).map fun u =>
        (keys m r).map fun v => fixedSeeds w n (m := m) (Program.join u v)) := by
  let X := (base m : Word m)
  let ys := table (compile X r)
  exact across_spec (table (compile X l)) (fun u => across (keys m r) (joinGroup w n m u))
    (fun u => bindRows ys (rawJoin u))
    (fun u => (keys m r).map fun v => fixedSeeds w n (m := m) (Program.join u v))
    (fun u => charge ys fun v => joinVisits u.2.2 v.2.2)
    (fun u => across_spec ys (joinGroup w n m u) (rawJoin u)
      (fun v => fixedSeeds w n (m := m) (Program.join u v))
      (fun v => joinVisits u.2.2 v.2.2) (join_group w n m u))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.edge_group
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.add_layer
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.drop_layer
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.edge_layer
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.join_layer
