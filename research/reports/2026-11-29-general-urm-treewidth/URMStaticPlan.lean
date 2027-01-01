import URMStaticRows

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static
open URMChoice URMTreewidth

variable {V : Type} {b t m : ℕ}

/-- Both structural edge branches are compiled independently of the
two mask bits. The sign and the factor for taking an edge are constants. -/
def skipRows (m : ℕ) (e : Sym2 V) (o : Option (URMForestLift.Reduction.Output.Entry b)) :
    Blocks (State b) V m :=
  o.toList.map fun r => (key r.2.2.1,Term.skip e ((r.2.2.2 : Word m) * 1))

def takeRows (m : ℕ) (e : Sym2 V) (o : Option (URMForestLift.Reduction.Output.Entry b)) :
    Blocks (State b) V m :=
  o.toList.map fun r => (key r.2.2.1,Term.take e ((r.2.2.2 : Word m) * -(base m : Word m)))

def edgeRows (m : ℕ) (e : Sym2 V) (x y : Fin b) (u : State b) :=
  skipRows m e (Edge.branch u.2.2 x y false) ++ takeRows m e (Edge.branch u.2.2 x y true)

variable [LinearOrder V]

/-- Only the decomposition, the slot assignment and the residue width
enter this recursion. A child table is computed once per tree arc. -/
def network (m : ℕ) : NiceTD V → (V → Fin (t+1)) → Blocks (State (t+1)) V m
  | .leaf, _ => groupRows (literals [(key (initial (t+1)),0,1)])
  | .introV v c, f =>
    groupRows (expand (network m c f) fun u => literals (introduce (f v) u))
  | .forgetV v c, f =>
    let g := restore (c.bag.erase v) f v
    groupRows (expand (network m c g) fun u => literals (forget (g v) u))
  | .introE u v c, f =>
    groupRows (expand (network m c f) (edgeRows m s(u,v) (f u) (f v)))
  | .join l r, f =>
    let left := network m l f
    let right := network m r f
    groupRows (expand left fun u => expand right fun v => literals (Program.join u v))

def output (t : ℕ) (td : NiceTD V) :=
  fetch (key (initial (t+1))) (network td.introEdges.card td (fun _ => (0 : Fin (t+1))))

variable (a : Input V)

theorem fold_skip (e : Sym2 V) (o : Option (URMForestLift.Reduction.Output.Entry b)) (f : State b → Result m) :
    fold a f (skipRows m e o) =
      eval f (if decide (e ∈ a.required) then [] else o.toList.map (finish 0 1)) := by
  by_cases h : e ∈ a.required <;> cases o <;>
    simp [skipRows,fold,meaning,h,tensor,eval,finish,plus_none,plus]

theorem fold_take (e : Sym2 V) (o : Option (URMForestLift.Reduction.Output.Entry b)) (f : State b → Result m) :
    fold a f (takeRows m e o) =
      eval f (if decide (e ∈ a.allowed) then
        o.toList.map (finish (a.weight e) (-(base m : Word m))) else []) := by
  by_cases h : e ∈ a.allowed <;> cases o <;>
    simp [takeRows,fold,meaning,h,tensor,eval,finish,plus_none,plus]

theorem fold_edge (e : Sym2 V) (x y : Fin b) (u : State b) (f : State b → Result m) :
    fold a f (edgeRows m e x y u) = eval f (edge (base m : Word m) x y
      (decide (e ∈ a.required)) (decide (e ∈ a.allowed)) (a.weight e) u) := by
  rw [edgeRows,fold_append,fold_skip,fold_take,edge,eval_append]

theorem network_unique (td : NiceTD V) (f : V → Fin (t+1)) :
    ((network m td f).map Prod.fst).Nodup := by
  cases td <;> rw [network] <;> exact group_unique _

/-- Only the evaluations agree. Filtering inactive rows after collecting
need not recover the relative order of the sparse table. -/
theorem network_eval (td : NiceTD V) (f : V → Fin (t+1)) (q : State (t+1) → Result m) :
    fold a q (network m td f) =
      eval q (table (compile (base m : Word m) (schedule a td f))) := by
  induction td generalizing f q with
  | leaf => rw [network,fold_group,fold_literals,schedule,compile,table,eval_collect]
  | introV v c ih =>
    simp only [network,fold_group,fold_expand,fold_literals,ih,
      schedule,compile,table,eval_collect,eval_bind]
  | forgetV v c ih =>
    simp only [network,fold_group,fold_expand,fold_literals,ih,
      schedule,compile,table,eval_collect,eval_bind]
  | introE u v c ih =>
    simp only [network,fold_group,fold_expand,fold_edge,ih,
      schedule,compile,table,eval_collect,eval_bind]
  | join l r il ir =>
    simp only [network,fold_group,fold_expand,fold_literals,il,ir,
      schedule,compile,table,eval_collect,eval_bind]

theorem output_eval [Fintype V] (t : ℕ) (td : NiceTD V) : meaning a (output t td) = packed a t td := by
  rw [output,fetch_spec a _ _ (network_unique _ _),network_eval] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.fold_skip
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.fold_take
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.fold_edge
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.network_unique
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.network_eval
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.output_eval
