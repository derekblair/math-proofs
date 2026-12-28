import MathProofs.HasseJump.BagActiveMinimum
import MathProofs.HasseJump.BagTableCost

/-! # Charging all intermediate tables on the original vertex names

A tape still has the full vertex budget, including its unary indices.
Only the number of keys and the round count use the smaller set.
-/

namespace HasseJump.Frontier.Exact.Active
open HasseTreedepth Param BagTree Transfer.Traversal
open Transfer (listBudget listBudget_bound)

theorem table_size (P : Poset) (k j : ℕ) :
    csize (table P k j) ≤ listBudget (3^(vertices P).length) (tapeSpace P.code.N) := by
  cases j with
  | zero =>
    change csize ([] : Bank) ≤ _
    simp [listBudget]
  | succ j =>
    apply listBudget_bound (table_length P k j).le
    intro w m
    rw [table,Function.iterate_succ_apply',nextBank] at m
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    change csize (pick (cellBit P k a) (pool a.2 (table P k j))) ≤ _
    unfold pick
    cases e : (pool a.2 (table P k j)).find? (cellBit P k a) with
    | none =>
      change csize ([] : Tape) ≤ _
      simp [tapeSpace,listBudget]
    | some v => exact cell_size (List.find?_some e)

variable {M : CostModel}

theorem pts_incident : PTS M fun q : Poset × ℕ => incident q.1 q.2 := by
  have p : PTS M fun q : Poset × ℕ => q.1.code := PTS.fst.comp pts_posetCode
  have g : PTS M fun q : (Poset × ℕ) × ℕ => coverRows q.1.1.code :=
    pts_up (p.comp pts_coverRows)
  have adj := (pts_entry g PTS.fst.snd' PTS.snd).or' (pts_entry g PTS.snd PTS.fst.snd')
  exact pts_anyB (PTS.range' (p.comp pts_N)) adj

theorem pts_vertices : PTS M vertices :=
  PTS.filter₂ (P := incident) (PTS.range' (pts_posetCode.comp pts_N)) pts_incident

theorem pts_isolates : PTS M isolates :=
  PTS.filter₂ (P := fun P i => !(incident P i)) (PTS.range' (pts_posetCode.comp pts_N))
    pts_incident.not'

theorem pts_extra : PTS M extra := by
  have step : PTS M fun q : List ℕ × ℕ => [(true,[q.2]),(false,[])] :=
    PTS.cons' ((PTS.const true).pair (PTS.cons' PTS.snd (PTS.const []))) (PTS.const [(false,[])])
  exact PTS.flatMap₂ (F := fun _ i => [(true,[i]),(false,[])]) PTS.ident step

theorem pts_expand : PTS M fun x : Poset × Tape => expand x.1 x.2 :=
  PTS.append' PTS.snd ((PTS.fst.comp pts_isolates).comp pts_extra)

variable {A : Type} [Code A] {P : A → Poset} {K : A → ℕ}

theorem pts_table (p : PTS M P) (k : PTS M K)
    (power : PolyIn (fun x => 3^(vertices (P x)).length) csize) :
    PTS M fun x => table (P x) (K x) ((vertices (P x)).length+1) := by
  have n := (p.comp pts_posetCode).comp pts_N
  have u : PolyIn (fun x => (P x).code.N) csize := n.2.mono fun _ => by simp
  have rows := ((PolyIn.const 2).mul u).add (PolyIn.const 1)
  have cells := ((u.mul u).add u).add (PolyIn.const 4)
  have tape := ((rows.mul cells).add rows).add (PolyIn.const 1)
  have space : PolyIn (fun x => listBudget (3^(vertices (P x)).length)
      (tapeSpace (P x).code.N)) csize :=
    ((power.mul tape).add power).add (PolyIn.const 1)
  have vs := p.comp pts_vertices
  have keys := pts_assignments vs power
  have op : PTS M fun q : A × Bank × ℕ =>
      nextBank (P q.1) (K q.1) (assignments (vertices (P q.1))) q.2.1 :=
    ((pts_up p).pair ((pts_up k).pair ((pts_up keys).pair PTS.snd.fst'))).comp pts_nextBank
  have ticks := PTS.range' ((PTS.length' vs).add (PTS.const 1))
  refine (pts_foldl_gen op PTS.ident (PTS.const []) ticks space ?_).of_eq fun x => ?_
  · intro x i _
    change csize (((List.range ((vertices (P x)).length+1)).take i).foldl
      (fun d _ => nextBank (P x) (K x) (assignments (vertices (P x))) d) []) ≤ _
    rw [fold_ticks]
    exact table_size (P x) (K x) _
  · change table (P x) (K x) ((vertices (P x)).length+1) =
      (List.range ((vertices (P x)).length+1)).foldl
        (fun d _ => nextBank (P x) (K x) (assignments (vertices (P x))) d) []
    rw [fold_ticks,List.length_range,table]

end HasseJump.Frontier.Exact.Active
