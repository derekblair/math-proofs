import MathProofs.HasseJump.BagBlocksMinimum
import MathProofs.HasseJump.BagTableCost

/-! # Computing the component keys and updating the table

The bound on the local enumeration holds even at out-of-range
indices. This permits a single machine for every flat-map call.
-/

namespace HasseJump.Frontier.Exact.Blocks
open HasseTreedepth Param BagTree Transfer.Traversal
open Transfer (listBudget listBudget_bound)

variable {M : CostModel}

theorem pts_reached : PTS M fun q : Poset × ℕ => reached q.1 q.2 := by
  have p : PTS M fun q : Poset × ℕ => q.1.code := PTS.fst.comp pts_posetCode
  have n := p.comp pts_N
  have g : PTS M fun q : Refinement.Args ((Poset × ℕ) × ℕ) =>
      coverRows q.1.1.1.code := pts_up (pts_up (p.comp pts_coverRows))
  have edge := (pts_entry g PTS.snd.fst' PTS.snd.snd').or'
    (pts_entry g PTS.snd.snd' PTS.snd.fst')
  have bit := (PTS.eq' PTS.snd.fst' PTS.snd.snd').or' edge
  have cell := StrictPath.pts_cell (R := fun q : (Poset × ℕ) × ℕ => step q.1.1)
    bit (pts_up n) PTS.fst.snd' PTS.snd
  exact PTS.filter₂ (P := fun q : Poset × ℕ => StrictPath.cell (step q.1) q.1.code.N q.2)
    (PTS.range' n) cell

theorem pts_label : PTS M fun q : Poset × ℕ => label q.1 q.2 := pts_maxList pts_reached

theorem pts_members : PTS M fun q : Poset × ℕ => members q.1 q.2 := by
  have n : PTS M fun q : Poset × ℕ => q.1.code.N := (PTS.fst.comp pts_posetCode).comp pts_N
  have l : PTS M fun q : (Poset × ℕ) × ℕ => label q.1.1 q.2 :=
    (PTS.fst.fst'.pair PTS.snd).comp pts_label
  exact PTS.filter₂ (P := fun (q : Poset × ℕ) x => decide (label q.1 x = q.2)) (PTS.range' n)
    (PTS.eq' l PTS.fst.snd')

theorem pts_remaining : PTS M fun q : Poset × ℕ => remaining q.1 q.2 := by
  have n : PTS M fun q : Poset × ℕ => q.1.code.N := (PTS.fst.comp pts_posetCode).comp pts_N
  have l : PTS M fun q : (Poset × ℕ) × ℕ => label q.1.1 q.2 :=
    (PTS.fst.fst'.pair PTS.snd).comp pts_label
  exact PTS.filter₂ (P := fun (q : Poset × ℕ) x => decide (q.2 ≤ label q.1 x)) (PTS.range' n)
    (PTS.le' PTS.fst.snd' l)

theorem pts_largest : PTS M largest :=
  pts_maxList (PTS.map₂ (F := fun P i => (members P i).length)
    (PTS.range' (pts_posetCode.comp pts_N)) (PTS.length' pts_members))

theorem table_length (P : Poset) (k j : ℕ) :
    (table P k (j+1)).length = (keys P).length := by
  rw [table,Function.iterate_succ_apply',nextBank,List.length_map]

theorem table_size (P : Poset) (k j : ℕ) :
    csize (table P k j) ≤ listBudget (keys P).length (tapeSpace P.code.N) := by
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

variable {A : Type} [Code A] {P : A → Poset} {K : A → ℕ}

theorem pts_keys (p : PTS M P) (power : PolyIn (fun x => 3^largest (P x)) csize) :
    PTS M fun x => keys (P x) := by
  have n := (p.comp pts_posetCode).comp pts_N
  have index : PTS M fun q : A × ℕ => (P q.1,q.2) := (pts_up p).pair PTS.snd
  have next : PolyIn (fun q : A × ℕ => 3^largest (P q.1)) csize :=
    PolyIn.comp (f := Prod.fst) power (PTS.fst (M := M)).2
  have ps := pts_assignments (index.comp pts_members) (next.mono fun q =>
    Nat.pow_le_pow_right (by decide : 0 < 3) (le_largest (P q.1) q.2))
  exact PTS.append'
    (PTS.flatMap₂ (F := fun x i => assignments (members (P x) i)) (PTS.range' n) ps)
    (PTS.map₂ (F := fun x i => (remaining (P x) i,([] : List ℕ)))
      (PTS.range' (n.add (PTS.const 1))) ((index.comp pts_remaining).pair (PTS.const [])))

theorem pts_table (p : PTS M P) (k : PTS M K)
    (power : PolyIn (fun x => 3^largest (P x)) csize) :
    PTS M fun x => table (P x) (K x) ((P x).code.N+1) := by
  have n := (p.comp pts_posetCode).comp pts_N
  have u : PolyIn (fun x => (P x).code.N) csize := n.2.mono fun _ => by simp
  have rows := ((PolyIn.const 2).mul u).add (PolyIn.const 1)
  have cells := ((u.mul u).add u).add (PolyIn.const 4)
  have tape := ((rows.mul cells).add rows).add (PolyIn.const 1)
  have ks := pts_keys p power
  have len : PolyIn (fun x => (keys (P x)).length) csize := ks.2.mono fun _ => length_le_csize _
  have space : PolyIn (fun x => listBudget (keys (P x)).length (tapeSpace (P x).code.N)) csize :=
    ((len.mul tape).add len).add (PolyIn.const 1)
  have op : PTS M fun q : A × Bank × ℕ =>
      nextBank (P q.1) (K q.1) (keys (P q.1)) q.2.1 :=
    ((pts_up p).pair ((pts_up k).pair ((pts_up ks).pair PTS.snd.fst'))).comp pts_nextBank
  have ticks := PTS.range' (n.add (PTS.const 1))
  refine (pts_foldl_gen op PTS.ident (PTS.const []) ticks space ?_).of_eq fun x => ?_
  · intro x i _
    change csize (((List.range ((P x).code.N+1)).take i).foldl
      (fun d _ => nextBank (P x) (K x) (keys (P x)) d) []) ≤ _
    rw [fold_ticks]
    exact table_size (P x) (K x) _
  · change table (P x) (K x) ((P x).code.N+1) =
      (List.range ((P x).code.N+1)).foldl
        (fun d _ => nextBank (P x) (K x) (keys (P x)) d) []
    rw [fold_ticks,List.length_range,table]

end HasseJump.Frontier.Exact.Blocks
