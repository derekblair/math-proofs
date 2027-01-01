import URMProducerTable

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
open KeyBits.Canon URMChoice

/-- Each child tuple contributes one group, including tuples with no
accepted branch. Keep the states in emission order, and nest only the
actions. Visits include the code space before filtering. -/
structure BranchGroup (b : ℕ) (α : Type) where
  states : List (State b)
  actions : α
  visits : ℕ

variable {b w n m : ℕ} {α : Type}

def across (us : List (State b)) (step : State b → BranchGroup b α) : BranchGroup b (List α) :=
  let gs := us.map step
  ⟨gs.flatMap BranchGroup.states,gs.map BranchGroup.actions,(gs.map BranchGroup.visits).sum⟩

theorem across_spec (xs : Rows (State b) (Word m)) (step : State b → BranchGroup b α)
    (raw : State b → Rows (State b) (Word m)) (actions : State b → α)
    (visits : State b → ℕ)
    (ok : ∀ u, step u = ⟨(raw u).map Prod.fst,actions u,visits u⟩) :
    across (xs.map Prod.fst) step =
      ⟨(bindRows xs raw).map Prod.fst,(xs.map Prod.fst).map actions,charge xs visits⟩ := by
  have keys (a : Value (Word m)) (ys : Rows (State b) (Word m)) :
      (URMChoice.extend a ys).map Prod.fst = ys.map Prod.fst := by
    simp only [URMChoice.extend,List.map_map,Function.comp_def]
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨u,a⟩ := p
    have front : across (((u,a)::ps).map Prod.fst) step =
        let g := across (ps.map Prod.fst) step
        ⟨(step u).states ++ g.states,(step u).actions::g.actions,(step u).visits+g.visits⟩ := by
      simp only [across,List.map_cons,List.flatMap_cons,List.sum_cons]
    rw [front,ok,ih]
    simp only [bindRows,List.flatMap_cons,List.map_append,keys,List.map_cons,charge,List.sum_cons]

theorem uniform_visits (xs : Rows (State b) (Word m)) (d : ℕ) :
    charge xs (fun _ => d) = d * xs.length := by
  induction xs with
  | nil => simp [charge]
  | cons p ps ih =>
    simp only [charge,List.map_cons,List.sum_cons,List.length_cons,mul_add,mul_one] at ih ⊢
    omega

abbrev Actions (w n m : ℕ) := List (Seed w n m)

def fixedGroup (w n visits : ℕ) (xs : Rows (State b) (Word m)) : BranchGroup b (Actions w n m) :=
  ⟨xs.map Prod.fst,fixedSeeds w n xs,visits⟩

def addGroup (w n m : ℕ) (x : Fin b) (u : State b) : BranchGroup b (Actions w n m) :=
  fixedGroup w n (introVisits u.2.2) (rawIntro x u)

def dropGroup (w n m : ℕ) (x : Fin b) (u : State b) : BranchGroup b (Actions w n m) :=
  fixedGroup w n 1 (rawForget x u)

def joinGroup (w n m : ℕ) (u v : State b) : BranchGroup b (Actions w n m) :=
  fixedGroup w n (joinVisits u.2.2 v.2.2) (rawJoin u v)

theorem add_group (w n m : ℕ) (x : Fin b) (u : State b) :
    addGroup w n m x u = ⟨(rawIntro (R := Word m) x u).map Prod.fst,
      fixedSeeds w n (introduce x u),introVisits u.2.2⟩ := by
  by_cases h : u.2.2.1 x = true <;>
    simp [addGroup,fixedGroup,rawIntro,introduce,h,fixedSeeds,Function.comp_def]

theorem drop_group (w n m : ℕ) (x : Fin b) (u : State b) :
    dropGroup w n m x u = ⟨(rawForget (R := Word m) x u).map Prod.fst,
      fixedSeeds w n (forget x u),1⟩ := by
  simp only [dropGroup,fixedGroup,fixedSeeds,rawForget,forget,List.map_map,
    Function.comp_def,rawFinish,finish]

theorem join_group (w n m : ℕ) (u v : State b) :
    joinGroup w n m u v = ⟨(rawJoin (R := Word m) u v).map Prod.fst,
      fixedSeeds w n (Program.join u v),joinVisits u.2.2 v.2.2⟩ := by
  simp only [joinGroup,fixedGroup,fixedSeeds,rawJoin,Program.join,List.map_map,
    Function.comp_def,rawFinish,finish]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.across_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.uniform_visits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.add_group
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.drop_group
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.join_group
