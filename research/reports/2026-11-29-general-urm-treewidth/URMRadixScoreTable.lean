import URMRadixScoreRows

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit
open URMChoice URMTreewidth
variable {K : Type} [DecidableEq K] {m n b : ℕ}

/-- Load only the local branch outputs. Child values stay on wires,
including between the two products of a join. Key operations and
generation of the local lists are the existing numbered routines. -/
def wireTable (n : ℕ) : Plan K (Word m) → WireRows K n m
  | .leaf xs => wireCollect (xs.map (loadRow n))
  | .unary g t => wireCollect (wireBind (wireTable n t) fun k => (g k).map (loadRow n))
  | .join g l r =>
    let left := wireTable n l
    let right := wireTable n r
    wireCollect (wireBind left fun j => wireBind right fun k => (g j k).map (loadRow n))

/-- The same bias is used at every node. Disjoint score allowances
make both binds at a join safe even with negative input weights. -/
theorem wireTable_spec (X : Word m) (t : Tree b) (cap : total Storage.price t < 2^n) :
    Models (total Storage.price t) (wireTable n (compile X t)) (table (compile X t)) := by
  induction t with
  | empty =>
    rw [compile,wireTable,table]
    apply Models.collected
    exact Models.load _ cap (by simp)
  | add x t ih =>
    change total Storage.price t + 0 < 2^n at cap
    rw [compile,wireTable,table]
    apply Models.collected
    refine Models.bind (U := 0) (ih cap) ?_ cap
    intro u
    refine Models.load _ (by omega) ?_
    intro p hp
    simp [(intro_contribution x u hp).score]
  | drop x t ih =>
    change total Storage.price t + 0 < 2^n at cap
    rw [compile,wireTable,table]
    apply Models.collected
    refine Models.bind (U := 0) (ih cap) ?_ cap
    intro u
    refine Models.load _ (by omega) ?_
    intro p hp
    simp [(drop_contribution x u hp).score]
  | edge x y r a w t ih =>
    change total Storage.price t + w.natAbs < 2^n at cap
    rw [compile,wireTable,table]
    apply Models.collected
    refine Models.bind (U := w.natAbs) (ih (by omega)) ?_ cap
    intro u
    refine Models.load _ (by omega) ?_
    intro p hp
    rcases edge_contribution X x y r a w u hp with ⟨_,h⟩|⟨_,_,_,h⟩ <;>
      simp [h.score]
  | join l r il ir =>
    change total Storage.price l + total Storage.price r + 0 < 2^n at cap
    rw [compile,wireTable,table]
    apply Models.collected
    refine Models.bind (U := total Storage.price r + 0) (il (by omega)) ?_ (by omega)
    intro u
    refine Models.bind (U := 0) (ir (by omega)) ?_ (by omega)
    intro v
    refine Models.load _ (by omega) ?_
    intro p hp
    simp [(join_contribution u v hp).2.score]

def wireLookup (k : K) : WireRows K n m → Option (Wires n m)
  | [] => none
  | (j,x) :: xs => if j = k then some x else wireLookup k xs

theorem readLookup (k : K) (xs : WireRows K n m)
    (d : ((xs.map readRow).map Prod.fst).Nodup) :
    (wireLookup k xs).map readValue = eval (probe k) (xs.map readRow) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨j,x⟩ := p
    simp only [List.map_cons,readRow,List.nodup_cons] at d
    rw [wireLookup,List.map_cons,readRow,eval_cons]
    by_cases h : j = k
    · subst j
      simp only [if_true,probe_missing k _ d.1,plus_none,Option.map_some]
    · rw [if_neg h,if_neg h,ih d.2] <;> rfl

theorem wireSolve (X : Word m) (t : Tree b) (cap : total Storage.price t < 2^n) :
    (wireLookup (key (initial b)) (wireTable n (compile X t))).map readValue = solve X t := by
  have eq := (wireTable_spec X t cap).same
  have d : (((wireTable n (compile X t)).map readRow).map Prod.fst).Nodup := by
    rw [eq]
    exact table_distinct _
  rw [readLookup _ _ d,eq,solve_eval]

theorem scheduled_value_result {V : Type} [LinearOrder V] [Fintype V]
    {G : SimpleGraph V} {t : ℕ} {td : NiceTD V} (a : Input V)
    (h : td.SubtreeValid G t) (B : ℕ)
    (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B) :
    let m := td.introEdges.card
    let n := Nat.log 2 m + 1 + B
    let p := compile (base m : Word m) (instructions a t td)
    (wireLookup (key (initial (t+1))) (wireTable n p)).map readValue = packed a t td := by
  intro m n p
  exact wireSolve (base m : Word m) (instructions a t td)
    (Storage.price_bound a h (fun _ => 0) B hw)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.wireTable_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.readLookup
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.wireSolve
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.scheduled_value_result
