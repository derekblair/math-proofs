import URMLinkGather

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker
open KeyBits Assembly Selector URMChoice

/-- Branch data has no register field. Even the two child references
at a join must come from the tables computed during assembly. -/
inductive Seed (w n m : ℕ) where
  | fixed (data : Wires n m)
  | skip (e : Bus w) (data : Wires n m)
  | take (e : Bus w) (data : Wires n m)

variable {V K : Type} {b w h n m : ℕ}

def startTask (h : ℕ) : Seed w n m → Task w h n m
  | .fixed x => .use ⟨⟨true,x⟩,false,zero w,false,zero h⟩
  | .skip e x => .skip e x
  | .take e x => .use (edgeArg h e x)

def fixedSeeds (w n : ℕ) (xs : Rows K (Word m)) : List (Seed w n m) :=
  xs.map fun a => .fixed (loadValue n a.2)

theorem fixed_tasks (h n : ℕ) (p : BitField (Sym2 V) w) (xs : Rows K (Word m)) :
    (fixedSeeds w n xs).map (startTask h) = tasks h n p (constants xs) := by
  simp only [fixedSeeds,tasks,constants,List.map_map,Function.comp_def] <;> rfl

def edgeSeeds (n m : ℕ) (e : Bus w) (x y : Fin b) (u : State b) : List (Seed w n m) :=
  let skip := (Edge.branch u.2.2 x y false).toList.map fun r =>
    Seed.skip e (loadValue n (0,(r.2.2.2 : Word m) * 1))
  let take := (Edge.branch u.2.2 x y true).toList.map fun r =>
    Seed.take e (loadValue n (0,(r.2.2.2 : Word m) * -(base m : Word m)))
  skip ++ take

theorem edge_tasks (h n m : ℕ) (p : BitField (Sym2 V) w) (e : Sym2 V)
    (x y : Fin b) (u : State b) :
    (edgeSeeds n m (p.bits e) x y u).map (startTask h) =
      tasks h n p (edgeJobs m e x y u) := by
  simp only [edgeSeeds,tasks,edgeJobs,List.map_append,List.map_map,Function.comp_def] <;> rfl

/-- Group j contains the local continuations of child row j, even
when that list is empty. A join applies this operation twice. -/
def attach (xs : Entries w h n m) (groups : List (List (Task w h n m))) :=
  (List.zip xs groups).flatMap fun a => a.2.map (Task.times a.1.2)

theorem attach_spec (h n : ℕ) (p : BitField (Sym2 V) w)
    (xs : Table (State b) V m) (ks : List (State b))
    (same : xs.map Prod.fst = ks)
    (f : State b → List (Task w h n m)) (g : State b → Jobs (State b) V m)
    (step : ∀ k, f k = tasks h n p (g k)) :
    attach (store h n p (Canon.stored xs)) (ks.map f) = tasks h n p (spread xs g) := by
  subst ks
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨k,x⟩ := a
    have head : (f k).map (Task.times (absolute h n p x)) =
        tasks h n p ((g k).map fun z => (z.1,Job.times x z.2)) := by
      rw [step k]
      simp only [tasks,List.map_map,Function.comp_def] <;> rfl
    have split : attach (store h n p (Canon.stored ((k,x)::xs)))
        ((((k,x)::xs).map Prod.fst).map f) =
        (f k).map (Task.times (absolute h n p x)) ++
          attach (store h n p (Canon.stored xs)) ((xs.map Prod.fst).map f) := rfl
    rw [split,head,ih]
    simp only [tasks,spread,List.flatMap_cons,List.map_append]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.fixed_tasks
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.edge_tasks
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.attach_spec
