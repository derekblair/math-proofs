import URMAssemblyJobs

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly
open URMChoice
variable {K V : Type} {n m b c : ℕ} {s : Book V n m}

def spread (xs : Table K V m) (g : K → Jobs K V m) : Jobs K V m :=
  xs.flatMap fun p => (g p.1).map fun q => (q.1,Job.times p.2 q.2)

def constants (xs : Rows K (Word m)) : Jobs K V m :=
  xs.map fun p => (p.1,Job.use (.fixed p.2))

def edgeJobs (m : ℕ) (e : Sym2 V) (x y : Fin b) (u : State b) : Jobs (State b) V m :=
  let skip := (Edge.branch u.2.2 x y false).toList.map fun r =>
    (key r.2.2.1,Job.skip e ((r.2.2.2 : Word m) * 1))
  let take := (Edge.branch u.2.2 x y true).toList.map fun r =>
    (key r.2.2.1,Job.use (Source.take e ((r.2.2.2 : Word m) * -(base m : Word m))))
  skip ++ take

theorem constants_spec (s : Book V n m) (c : ℕ) (xs : Rows K (Word m)) :
    Pairs (Ready s c) (constants xs) (literals xs) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    refine .cons x.1 ?_ ih
    exact ready_use (x := .fixed x.2) (z := .fixed x.2) ⟨trivial,fun _ => rfl⟩

theorem edge_spec (s : Book V n m) (e : Sym2 V) (x y : Fin b) (u : State b) :
    Pairs (Ready s 1) (edgeJobs m e x y u) (edgeRows m e x y u) := by
  unfold edgeJobs edgeRows skipRows takeRows
  apply Pairs.append
  · cases Edge.branch u.2.2 x y false with
    | none => exact .nil
    | some r => exact .cons (key r.2.2.1) (ready_skip s e ((r.2.2.2 : Word m) * 1)) .nil
  · cases Edge.branch u.2.2 x y true with
    | none => exact .nil
    | some r =>
      let w := (r.2.2.2 : Word m) * -(base m : Word m)
      have hit : Holds s (.take e w) (.take e w) := ⟨trivial,fun _ => rfl⟩
      exact .cons (key r.2.2.1) (ready_use (c := 1) hit) .nil

theorem factor_spec {x : Source V m} {z : Term V m} (h : Holds s x z)
    {xs : Jobs K V m} {ys : Blocks K V m} (g : Pairs (Ready s c) xs ys) :
    Pairs (Ready s (c+1))
      (xs.map fun q => (q.1,Job.times x q.2)) (ys.map fun q => (q.1,Term.mul z q.2)) := by
  induction g with
  | nil => exact .nil
  | cons k a _ ih => exact .cons k (ready_times h a) ih

/-- Apply once for a unary node or twice for a join. A repeated reference
to a child needs one product regardless of the size of that subtree. -/
theorem spread_spec {xs : Table K V m} {ys : Blocks K V m}
    {g : K → Jobs K V m} {f : K → Blocks K V m}
    (h : Pairs (Holds s) xs ys) (step : ∀ k, Pairs (Ready s c) (g k) (f k)) :
    Pairs (Ready s (c+1)) (spread xs g) (expand ys f) := by
  induction h with
  | nil => exact .nil
  | cons k a _ ih =>
    rw [spread,expand,List.flatMap_cons,List.flatMap_cons]
    exact (factor_spec a (step k)).append ih

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.constants_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.edge_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.factor_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.spread_spec
