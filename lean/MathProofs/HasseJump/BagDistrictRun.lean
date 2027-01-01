import MathProofs.HasseJump.BagDistrictCost

/-! # Running all rounds and retrieving a minimizing tape -/

namespace HasseJump.Frontier.Exact.District
open HasseTreedepth Param BagTree Transfer.Traversal
open Transfer (listBudget listBudget_bound)

variable {M : CostModel}

theorem table_length (P : Poset) (K k j : ℕ) :
    (table P K k (j+1)).length = (keys P K).length := by
  rw [table,Function.iterate_succ_apply',nextBank,List.length_map]

theorem table_size (P : Poset) (K k j : ℕ) :
    csize (table P K k j) ≤ listBudget (keys P K).length (tapeSpace P.code.N) := by
  cases j with
  | zero =>
    change csize ([] : Bank) ≤ _
    simp [listBudget]
  | succ j =>
    apply listBudget_bound (table_length P K k j).le
    intro w m
    rw [table,Function.iterate_succ_apply',nextBank] at m
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    change csize (pick (cellBit P k a) (pool a.2 (table P K k j))) ≤ _
    unfold pick
    cases e : (pool a.2 (table P K k j)).find? (cellBit P k a) with
    | none =>
      change csize ([] : Tape) ≤ _
      simp [tapeSpace,listBudget]
    | some v => exact cell_size (List.find?_some e)

variable {A : Type} [Code A] {P : A → Poset} {K L : A → ℕ}

theorem pts_table (p : PTS M P) (l : PTS M L) (k : PTS M K)
    (power : PolyIn (fun x => (Blocks.largest (P x)+1)^(L x+1)) csize) :
    PTS M fun x => table (P x) (L x) (K x) ((P x).code.N+1) := by
  have n := (p.comp pts_posetCode).comp pts_N
  have u : PolyIn (fun x => (P x).code.N) csize := n.2.mono fun _ => by simp
  have rows := ((PolyIn.const 2).mul u).add (PolyIn.const 1)
  have cells := ((u.mul u).add u).add (PolyIn.const 4)
  have tape := ((rows.mul cells).add rows).add (PolyIn.const 1)
  have ks := pts_keys p l power
  have len : PolyIn (fun x => (keys (P x) (L x)).length) csize := ks.2.mono fun _ => length_le_csize _
  have space : PolyIn (fun x => listBudget (keys (P x) (L x)).length (tapeSpace (P x).code.N)) csize :=
    ((len.mul tape).add len).add (PolyIn.const 1)
  have op : PTS M fun q : A × Bank × ℕ =>
      nextBank (P q.1) (K q.1) (keys (P q.1) (L q.1)) q.2.1 :=
    ((pts_up p).pair ((pts_up k).pair ((pts_up ks).pair PTS.snd.fst'))).comp pts_nextBank
  have ticks := PTS.range' (n.add (PTS.const 1))
  refine (pts_foldl_gen op PTS.ident (PTS.const []) ticks space ?_).of_eq fun x => ?_
  · intro x i _
    change csize (((List.range ((P x).code.N+1)).take i).foldl
      (fun d _ => nextBank (P x) (K x) (keys (P x) (L x)) d) []) ≤ _
    rw [fold_ticks]
    exact table_size (P x) (L x) (K x) _
  · change table (P x) (L x) (K x) ((P x).code.N+1) =
      (List.range ((P x).code.N+1)).foldl
        (fun d _ => nextBank (P x) (K x) (keys (P x) (L x)) d) []
    rw [fold_ticks,List.length_range,table]

theorem pts_searchAt (p : PTS M P) (l : PTS M L) (k : PTS M K)
    (power : PolyIn (fun x => (Blocks.largest (P x)+1)^(L x+1)) csize) :
    PTS M fun x => searchAt (P x) (L x) (K x) :=
  pts_pick (p := fun x => shortBit (P x) (K x)) (pts_table p l k power)
    (((pts_up p).pair ((pts_up k).pair PTS.snd)).comp pts_shortBit)

theorem pts_least (p : PTS M P) (l : PTS M L)
    (power : PolyIn (fun x => (Blocks.largest (P x)+1)^(L x+1)) csize) :
    PTS M fun x => least (P x) (L x) := by
  have n := l.add (PTS.const 1)
  have next : PolyIn (fun q : A × ℕ => (Blocks.largest (P q.1)+1)^(L q.1+1)) csize :=
    PolyIn.comp (f := Prod.fst) power (PTS.fst (M := M)).2
  have w := pts_searchAt (P := fun q : A × ℕ => P q.1) (K := Prod.snd)
    (L := fun q : A × ℕ => L q.1) (pts_up p) (pts_up l) PTS.snd next
  have test := ((pts_up p).pair (PTS.snd.pair w)).comp pts_shortBit
  exact PTS.length' (PTS.filter₂ (P := fun x => reject (P x) (L x)) (PTS.range' n) test.not')

theorem pts_bestTape (p : PTS M P) (l : PTS M L)
    (power : PolyIn (fun x => (Blocks.largest (P x)+1)^(L x+1)) csize) :
    PTS M fun x => bestTape (P x) (L x) := by
  have k := pts_least p l power
  exact k.pair (pts_searchAt p l k power)

theorem cutoff_time (M : CostModel) :
    ∃ time, M.Runs (fun q : Poset × ℕ => bestTape q.1 q.2) time ∧
      PolyIn time (fun q => (Blocks.largest q.1+1)^(q.2+1) + csize q) := by
  let B := fun q : Poset × ℕ => Blocks.largest q.1+1
  let E := fun q : Poset × ℕ => q.2+1
  have b : PTS M B := (PTS.fst.comp Blocks.pts_largest).add (PTS.const 1)
  have e : PTS M E := PTS.snd.add (PTS.const 1)
  have v : PTS M fun x : PowerPad B E => x.val := PTS.ident.recode fun _ => rfl
  exact unpadPower (f := fun q : Poset × ℕ => bestTape q.1 q.2) b e
    (pts_bestTape v.fst'.fst' v.fst'.snd' (v.snd'.2.mono fun x =>
      x.property.trans (by rw [csize_nat]; exact Nat.le_succ _)))

end HasseJump.Frontier.Exact.District
