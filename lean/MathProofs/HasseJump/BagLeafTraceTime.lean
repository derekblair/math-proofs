import MathProofs.HasseJump.BagLeafTraceReplay
import MathProofs.HasseJump.PatternCost

/-! # Polynomial-time recovery from the compiled rule table

Both the journal and the loop budget are computed from the table.
For arbitrary inputs the budget limits growth even on malformed rows.
For interior tables each derivable key returns the complete label and
arity tape in the original cell numbering. There is no charge here for
generating that numbering or constructing the table.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Trace
open HasseTreedepth Param Interior
open Transfer (pts_member)
open Transfer.Traversal (pts_tail fold_ticks)

variable {M : CostModel}

theorem nextIds_size (J : List Entry) (i : ℕ) :
    csize (nextIds J i) ≤ csize J := by
  unfold nextIds
  cases h : J.filter (fun e => decide (e.1 = i)) with
  | nil => exact one_le_csize J
  | cons e es =>
    have mem : e ∈ J.filter (fun e => decide (e.1 = i)) := by
      rw [h]
      exact List.mem_cons_self
    exact (csize_snd_le e).trans (csize_le_of_mem (List.mem_filter.mp mem).1)

theorem tick_size (J : List Entry) (s : State) :
    csize (tick J s) ≤ csize s + (2*csize J + 1) := by
  obtain ⟨todo,out⟩ := s
  cases todo with
  | nil => exact Nat.le_add_right _ _
  | cons i rest =>
    rw [tick_cons]
    let ks := nextIds J i
    have h : csize ks ≤ csize J := nextIds_size J i
    have rev : csize ks.reverse = csize ks := by simp [csize_list]
    have add := csize_append ks.reverse rest
    have len := length_le_csize ks
    change csize (ks.reverse ++ rest,(i,ks.length) :: out) ≤ _
    simp only [csize_prod,csize_cons,csize_nat]
    omega

theorem drive_size (J : List Entry) (i d : ℕ) :
    csize (drive J i d) ≤ csize (([i],[]) : State) + d*(2*csize J + 1) := by
  induction d with
  | zero => simp [drive]
  | succ d ih =>
    rw [drive,Function.iterate_succ_apply',Nat.succ_mul,← Nat.add_assoc]
    exact (tick_size J _).trans (Nat.add_le_add_right ih _)

theorem pts_nextIds : PTS M fun q : List Entry × ℕ => nextIds q.1 q.2 := by
  have rows := PTS.filter₂ (M := M) (P := fun (q : List Entry × ℕ) (e : Entry) =>
    decide (e.1 = q.2)) PTS.fst (PTS.eq' PTS.snd.fst' PTS.fst.snd')
  exact (PTS.getD' rows (PTS.const 0) (0,[])).snd'

theorem pts_tick : PTS M fun q : List Entry × State × ℕ => tick q.1 q.2.1 := by
  have s : PTS M fun q : List Entry × State × ℕ => q.2.1 := PTS.snd.fst'
  have i := PTS.getD' s.fst' (PTS.const 0) 0
  have ks := (PTS.fst.pair i).comp pts_nextIds
  have todo := PTS.append' (pts_reverse ks) (pts_tail s.fst' 0)
  have out := PTS.cons' (i.pair (PTS.length' ks)) s.snd'
  exact PTS.ite (PTS.eq' (PTS.length' s.fst') (PTS.const 0)).1 s (todo.pair out)

abbrev Request := List Entry × ℕ × ℕ

theorem pts_drive : PTS M fun q : Request => drive q.1 q.2.1 q.2.2 := by
  have init : PTS M fun q : Request => (([q.2.1],[]) : State) :=
    (PTS.cons' PTS.snd.fst' (PTS.const [])).pair (PTS.const [])
  have clock : PolyIn (fun q : Request => q.2.2) csize :=
    PolyIn.self.mono fun q => by
      have e := (csize_snd_le q.2).trans (csize_snd_le q)
      rw [csize_nat] at e
      omega
  have rows : PolyIn (fun q : Request => csize q.1) csize :=
    PolyIn.self.mono fun q => csize_fst_le q
  have lim := init.2.add (clock.mul (((PolyIn.const 2).mul rows).add (PolyIn.const 1)))
  have loop : PTS M fun q : Request =>
      (List.range q.2.2).foldl (fun s _ => tick q.1 s) ([q.2.1],[]) := by
    refine pts_foldl_gen pts_tick PTS.fst init (PTS.range' PTS.snd.snd') lim ?_
    intro q j le
    rw [List.length_range] at le
    change csize (((List.range q.2.2).take j).foldl (fun s _ => tick q.1 s) ([q.2.1],[])) ≤ _
    rw [fold_ticks,List.length_take,List.length_range,min_eq_left le]
    exact (drive_size _ _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)
  exact loop.of_eq fun q => by rw [fold_ticks,List.length_range,drive]

def recover (q : Table × ℕ) : Bool × Tape :=
  let J := (journal q.1).flatten
  let yes := decide (q.2 ∈ J.map Prod.fst)
  (yes,bif yes then (drive J q.2 q.1.length).2 else [])

theorem pts_recover : PTS M recover := by
  have js : PTS M fun q : Table × ℕ => (journal q.1).flatten :=
    (PTS.fst.comp pts_journal).comp PTS.flatten
  have yes := pts_member (js.comp (PTS.map' PTS.fst)) PTS.snd
  have tape := (js.pair (PTS.snd.pair (PTS.length' PTS.fst))).comp pts_drive
  exact yes.pair (PTS.cond' yes tape.snd' (PTS.const []))

theorem recover_eq {n : ℕ} (c : Config n) (L : List (Cell n)) (v : Cell n) :
    recover (compile c L,L.idxOf v) =
      if v ∈ (scan c L).keys then (true,write (fun x => L.idxOf x) ((scan c L).read v))
      else (false,[]) := by
  let J := (journal (compile c L)).flatten
  have ok : L.idxOf v ∈ J.map Prod.fst ↔ v ∈ (scan c L).keys := by
    have h : (∃ ks, (L.idxOf v,ks) ∈ J) ↔ v ∈ (scan c L).keys :=
      (journal_complete (R := system c L) (tag := fun x => L.idxOf x) (vs := L)
        (v := v) (fun _ m _ => (List.idxOf_inj m).mp) rfl).trans mem_run.symm
    rw [← h,List.mem_map]
    constructor
    · rintro ⟨⟨i,ks⟩,m,e⟩
      change i = L.idxOf v at e
      subst i
      exact ⟨ks,m⟩
    rintro ⟨ks,m⟩
    exact ⟨_,m,rfl⟩
  change (decide (L.idxOf v ∈ J.map Prod.fst),bif decide (L.idxOf v ∈ J.map Prod.fst)
    then (backtrack (compile c L) (L.idxOf v)).2 else []) = _
  by_cases m : v ∈ (scan c L).keys
  · rw [ite_eq_left m,decide_eq_true (ok.mpr m),backtrack_eq m]
    <;> rfl
  rw [ite_eq_right m,decide_eq_false (mt ok.mp m)]
  <;> rfl

theorem recover_time (M : CostModel) :
    ∃ τ, M.Runs recover τ ∧ PolyIn τ csize := (pts_recover (M := M)).1

end HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Trace
