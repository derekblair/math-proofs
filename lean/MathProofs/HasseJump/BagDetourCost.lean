import MathProofs.HasseJump.BagDetourTable

/-! # Cost of using a supplied directory

The bound includes panel generation, all synchronous rounds and
the final verification. It applies to every list of numerical rows.
-/

namespace HasseJump.Frontier.Exact.Corridor
open HasseTreedepth Param BagTree Transfer.Traversal
open Transfer (listBudget listBudget_bound)

variable {M : CostModel}

theorem table_length (P : Poset) (W : Directory) (k j : ℕ) :
    (table P W k (j+1)).length = (District.panel P W).length := by
  rw [table,Function.iterate_succ_apply',nextBank,List.length_map]

theorem table_size (P : Poset) (W : Directory) (k j : ℕ) :
    csize (table P W k j) ≤ listBudget (District.panel P W).length (tapeSpace P.code.N) := by
  cases j with
  | zero =>
    change csize ([] : Bank) ≤ _
    simp [listBudget]
  | succ j =>
    apply listBudget_bound (table_length P W k j).le
    intro w m
    rw [table,Function.iterate_succ_apply',nextBank] at m
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    change csize (pick (cellBit P k a) (pool a.2 (table P W k j))) ≤ _
    unfold pick
    cases e : (pool a.2 (table P W k j)).find? (cellBit P k a) with
    | none =>
      change csize ([] : Tape) ≤ _
      simp [tapeSpace,listBudget]
    | some v => exact cell_size (List.find?_some e)

variable {A : Type} [Code A] {P : A → Poset} {W : A → Directory} {K : A → ℕ}

theorem pts_table (p : PTS M P) (w : PTS M W) (k : PTS M K) :
    PTS M fun x => table (P x) (W x) (K x) ((P x).code.N+1) := by
  have n := (p.comp pts_posetCode).comp pts_N
  have u : PolyIn (fun x => (P x).code.N) csize := n.2.mono fun _ => by simp
  have rows := ((PolyIn.const 2).mul u).add (PolyIn.const 1)
  have cells := ((u.mul u).add u).add (PolyIn.const 4)
  have tape := ((rows.mul cells).add rows).add (PolyIn.const 1)
  have ks := District.pts_panel p w
  have len : PolyIn (fun x => (District.panel (P x) (W x)).length) csize := ks.2.mono fun _ => length_le_csize _
  have space : PolyIn (fun x => listBudget (District.panel (P x) (W x)).length (tapeSpace (P x).code.N)) csize :=
    ((len.mul tape).add len).add (PolyIn.const 1)
  have op : PTS M fun q : A × Bank × ℕ =>
      nextBank (P q.1) (K q.1) (District.panel (P q.1) (W q.1)) q.2.1 :=
    ((pts_up p).pair ((pts_up k).pair ((pts_up ks).pair PTS.snd.fst'))).comp pts_nextBank
  have ticks := PTS.range' (n.add (PTS.const 1))
  refine (pts_foldl_gen op PTS.ident (PTS.const []) ticks space ?_).of_eq fun x => ?_
  · intro x i _
    change csize (((List.range ((P x).code.N+1)).take i).foldl
      (fun d _ => nextBank (P x) (K x) (District.panel (P x) (W x)) d) []) ≤ _
    rw [fold_ticks]
    exact table_size (P x) (W x) (K x) _
  · change table (P x) (W x) (K x) ((P x).code.N+1) =
      (List.range ((P x).code.N+1)).foldl
        (fun d _ => nextBank (P x) (K x) (District.panel (P x) (W x)) d) []
    rw [fold_ticks,List.length_range,table]

theorem pts_run (p : PTS M P) (w : PTS M W) (k : PTS M K) :
    PTS M fun x => run (P x) (W x) (K x) :=
  pts_pick (p := fun x => shortBit (P x) (K x)) (pts_table p w k)
    (((pts_up p).pair ((pts_up k).pair PTS.snd)).comp pts_shortBit)

theorem pts_accepts (p : PTS M P) (w : PTS M W) (k : PTS M K) :
    PTS M fun x => accepts (P x) (W x) (K x) :=
  (p.pair (k.pair (pts_run p w k))).comp pts_shortBit

end HasseJump.Frontier.Exact.Corridor
