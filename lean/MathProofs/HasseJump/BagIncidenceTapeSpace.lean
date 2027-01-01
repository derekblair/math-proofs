import MathProofs.HasseJump.BagIncidenceTapeStep

/-! # Space on every prefix of the tape writer

A tick emits at most one row and pushes at most two jobs. Both new
jobs have bounded fuel. All five new rows are filters of the vertex
range, even when the completion data are arbitrary.
-/

namespace HasseJump.Frontier.Exact.Incidence.Coded.Writer
open HasseTreedepth Param
open Transfer (listBudget listBudget_bound)
open Transfer.Traversal (fold_ticks)

def growth (n : ℕ) := 2*n + 5 * listBudget n n + 20

private theorem filter_size (n : ℕ) (f : ℕ → Bool) :
    csize ((List.range n).filter f) ≤ listBudget n n := by
  apply listBudget_bound ((List.length_filter_le _ _).trans (List.length_range (n := n)).le)
  intro x hx
  exact List.mem_range.mp (List.mem_filter.mp hx).1

theorem tick_size (P : Poset) (m : Saved) (s : State) :
    csize (tick P m s) ≤ csize s + growth P.code.N := by
  rcases s with ⟨todo,out⟩
  cases todo with
  | nil =>
    have eq : tick P m ([],out) = ([],out) := by simp [tick]
    rw [eq]
    exact Nat.le_add_right _ _
  | cons j rest =>
    rw [tick_cons]
    let n := P.code.N
    let d := region P j.2.1 j.2.2
    let e := boundary P d j.2.2
    let z := least (pivots P m d e)
    have ba : csize (clean n j.2.2) ≤ listBudget n n := by
      unfold clean
      exact filter_size n _
    have cut (u v : List ℕ) : csize (difference n u v) ≤ listBudget n n := by
      unfold difference
      exact filter_size n _
    have br := cut j.2.1 d
    have bl := cut d [z]
    have be : csize (extend n z e) ≤ listBudget n n := by
      unfold extend
      exact filter_size n _
    dsimp only [n,z,e,d] at ba br bl be
    simp only [visit]
    split
    · rename_i h
      have cap : j.1 ≤ P.code.N+1 :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).2
      have tag := csize_bool_le false
      simp only [csize_prod,csize_cons,csize_nat,growth]
      omega
    · have tag := csize_bool_le true
      simp only [csize_prod,csize_cons,growth]
      omega

theorem stack_size (P : Poset) (m : Saved) (s : State) (k : ℕ) :
    csize ((tick P m)^[k] s) ≤ csize s + k * growth P.code.N := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul,← Nat.add_assoc]
    exact (tick_size P m _).trans (Nat.add_le_add_right ih _)

abbrev Input := Poset × Saved

theorem pts_writeTape {M : CostModel} :
    PTS M fun q : Input => writeTape q.1 q.2 := by
  have n : PTS M fun q : Input => q.1.code.N := (PTS.fst.comp pts_posetCode).comp pts_N
  have seed : PTS M fun q : Input => start q.1 := by
    have first := (n.add (PTS.const 1)).pair ((PTS.range' n).pair (PTS.const ([] : List ℕ)))
    exact (PTS.cons' first (PTS.const [])).pair (PTS.const [])
  have step : PTS M fun q : Input × State × ℕ => tick q.1.1 q.1.2 q.2.1 :=
    pts_tick PTS.fst.fst' PTS.fst.snd' PTS.snd.fst'
  have count := ((PTS.const 2).mul n).add (PTS.const 1)
  have u : PolyIn (fun q : Input => q.1.code.N) csize := n.2.mono fun _ => by simp
  have row := ((u.mul u).add u).add (PolyIn.const 1)
  have up : PolyIn (fun q : Input => growth q.1.code.N) csize :=
    (((PolyIn.const 2).mul u).add ((PolyIn.const 5).mul row)).add (PolyIn.const 20)
  have space := seed.2.add ((((PolyIn.const 2).mul u).add (PolyIn.const 1)).mul up)
  refine (pts_foldl_gen step PTS.ident seed (PTS.range' count) space ?_).snd'.of_eq fun q => ?_
  · intro q i _
    change csize (((List.range (2*q.1.code.N+1)).take i).foldl
      (fun s _ => tick q.1 q.2 s) (start q.1)) ≤ _
    rw [fold_ticks,List.length_take,List.length_range]
    exact (stack_size q.1 q.2 (start q.1) _).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (min_le_right _ _)) _)
  · change writeTape q.1 q.2 = ((List.range (2*q.1.code.N+1)).foldl
      (fun s _ => tick q.1 q.2 s) (start q.1)).2
    rw [fold_ticks,List.length_range] <;> rfl

end HasseJump.Frontier.Exact.Incidence.Coded.Writer
