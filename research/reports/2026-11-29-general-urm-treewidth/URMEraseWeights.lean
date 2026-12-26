import URMGuided
import URMFixedLevels

namespace URMForestLift.Reduction.Summary.Bits.Program.Bundle
open URMTreewidth
variable {b : ℕ}

def zeroWeight (p : Bundle b) : Bundle b := { p with weight := 0 }

theorem zero_add (x : Fin b) (p : Bundle b) :
    (add x p).map zeroWeight = add x (zeroWeight p) := by
  cases hx : p.state.2.2.1 x <;>
    simp only [add,zeroWeight,hx,Bool.false_eq_true,if_false,if_true,List.map_nil,
      List.map_cons,List.map_map,Function.comp_def,activate] <;> rfl

theorem zero_drop (x : Fin b) (p : Bundle b) :
    (drop x p).map zeroWeight = drop x (zeroWeight p) := by
  simp only [drop,zeroWeight,List.map_map,Function.comp_def,shrink,add_zero] <;> rfl

theorem zero_edge (x y : Fin b) (r a : Bool) (w : ℤ) (p : Bundle b) :
    (insertEdge x y r a w p).map zeroWeight = insertEdge x y r a 0 (zeroWeight p) := by
  cases r <;> cases a <;>
    simp only [insertEdge,Bool.false_eq_true,if_true,if_false,offer,zeroWeight,
      List.map_append,List.map_nil,List.map_map,Function.comp_def,shrink,add_zero] <;> rfl

theorem zero_merge (p q : Bundle b) :
    (merge p q).map zeroWeight = merge (zeroWeight p) (zeroWeight q) := by
  unfold merge
  change _ = (joinCodes p.state.2.2 q.state.2.2).filterMap (fun c =>
    (RowJoin.combine p.state.2.2 q.state.2.2 c).map (combine (zeroWeight p) (zeroWeight q) c))
  induction joinCodes p.state.2.2 q.state.2.2 with
  | nil => rfl
  | cons c cs ih =>
    cases hz : RowJoin.combine p.state.2.2 q.state.2.2 c with
    | none => simpa only [List.filterMap_cons,hz,Option.map_none] using ih
    | some z =>
      have head : zeroWeight (combine p q c z) =
          combine (zeroWeight p) (zeroWeight q) c z := by
        simp only [combine,zeroWeight,add_zero] <;> rfl
      simp only [List.filterMap_cons,hz,Option.map_some,List.map_cons,head,ih]

theorem after_map {A B C : Type} (xs : List A) (f : A → B) (g : B → List C) :
    (xs.map f).flatMap g = xs.flatMap (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.flatMap_cons,ih,List.flatMap_cons]

/-- Reset just the objective, leaving every state, degree, profile list
and list index untouched. This works even on a malformed tree. -/
theorem reset_schedule {V : Type} [DecidableEq V] {t : ℕ}
    (a : Input V) (td : NiceTD V) (f : V → Fin (t+1)) :
    (expand (schedule a td f)).map zeroWeight =
      expand (schedule { a with weight := fun _ => 0 } td f) := by
  induction td generalizing f with
  | leaf => rfl
  | introV x c ih =>
    rw [schedule,schedule,expand,expand,← ih f,after_map,Blocks.mapped]
    simp only [zero_add]
  | forgetV x c ih =>
    simp only [schedule,expand,← ih,after_map,Blocks.mapped,zero_drop]
  | introE x y c ih =>
    rw [schedule,schedule,expand,expand,← ih f,after_map,Blocks.mapped]
    simp only [zero_edge]
  | join l r hl hr =>
    rw [schedule,schedule,expand,expand,← hl f,← hr f]
    simp only [Blocks.mapped,after_map,zero_merge]

end URMForestLift.Reduction.Summary.Bits.Program.Bundle

namespace URMForestLift.Reduction.Summary.Bits.Program
open URMTreewidth
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ}
    {td : NiceTD V} {G : SimpleGraph V} {M : Finset (Sym2 V)}

def guidedLengths (td : NiceTD V) (t : ℕ) (M : Finset (Sym2 V)) :=
  lengths (guided M (fun _ => 0) td (fun _ => (0 : Fin (t+1))))

theorem objective_free (h : td.RootValid G t) (hm : IsMatching G M) (w : Sym2 V → ℤ) :
    lengths (fixedRuns td t w M) = guidedLengths td t M := by
  have eq : (fixedRuns td t w M).map Bundle.zeroWeight = fixedRuns td t (fun _ => 0) M :=
    Bundle.reset_schedule (fixedInput w M) td (fun _ => (0 : Fin (t+1)))
  rw [guidedLengths,guided_root h hm,← eq,lengths,lengths,Bundle.after_map] <;> rfl

end
end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Bundle.zero_add
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Bundle.zero_drop
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Bundle.zero_edge
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Bundle.zero_merge
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Bundle.after_map
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Bundle.reset_schedule
#print axioms URMForestLift.Reduction.Summary.Bits.Program.objective_free
