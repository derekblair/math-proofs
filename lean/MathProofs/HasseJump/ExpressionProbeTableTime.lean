import MathProofs.HasseJump.ExpressionProbeTableStepTime

/-! # Charging both loops of the exchange table

A round can retain a large initial accumulator. Every replacement,
however, is bounded using only the input directory. This controls all
prefixes separately in the inner and outer loops, without a promise
on the input lists or any semantic assumption on the span test.
-/

namespace HasseJump.Clique.Search.Probe.Table
open HasseTreedepth Param
open Frontier.Transfer (listBudget listBudget_bound)
open Frontier.Transfer.Traversal (fold_ticks)

variable {M : CostModel} {f : Check} {A : Type} [Code A]

private theorem pts_rounds {Y : Type} [Code Y] {I : A → Y} {N S : A → ℕ}
    (op : A → Y → Y) (step : PTS M fun z : A × Y => op z.1 z.2)
    (initial : PTS M I) (n : PTS M N) (size : PolyIn S csize)
    (limit : ∀ i y, op i y = y ∨ csize (op i y) ≤ S i) :
    PTS M fun i => (op i)^[N i] (I i) := by
  have bound (i : A) (j : ℕ) : csize ((op i)^[j] (I i)) ≤ csize (I i) + S i := by
    induction j with
    | zero => exact Nat.le_add_right _ _
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      rcases limit i ((op i)^[j] (I i)) with eq | small
      · rw [eq]
        exact ih
      · exact small.trans (Nat.le_add_left _ _)
  have one : PTS M fun z : A × Y × ℕ => op z.1 z.2.1 :=
    (PTS.fst.pair PTS.snd.fst').comp step
  refine (pts_foldl_gen one PTS.ident initial (PTS.range' n) (initial.2.add size) ?_).of_eq
    fun i => ?_
  · intro i j _
    change csize (((List.range (N i)).take j).foldl (fun y _ => op i y) (I i)) ≤ _
    rw [fold_ticks]
    exact bound i _
  · change (op i)^[N i] (I i) = (List.range (N i)).foldl (fun y _ => op i y) (I i)
    rw [fold_ticks,List.length_range]

def ticketBudget (q : Input) :=
  listBudget (csize (free q)) (csize (free q) + csize (tags (List.range q.1.code.N)) + 1)

theorem grow_size (f : Check) (q : Input) (b : Bank) (s : Tickets) :
    csize (grow f q b s) ≤ ticketBudget q := by
  unfold ticketBudget
  dsimp only [grow]
  apply listBudget_bound
  · rw [List.length_map]
    exact (List.length_filter_le _ _).trans (length_le_csize _)
  · intro a ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    rw [csize_prod]
    exact Nat.succ_le_succ (Nat.add_le_add (csize_le_of_mem (List.mem_filter.mp ht).1)
      (clip_size _ _))

theorem pts_search {Q : A → Input} {B : A → Bank}
    (hf : PTS M f) (q : PTS M Q) (b : PTS M B) :
    PTS M fun i => search f (Q i) (B i) := by
  have names := pts_free q
  have directory := pts_tags (PTS.range' (pts_orderSize q))
  have size : PolyIn (fun i => ticketBudget (Q i)) csize :=
    ((names.2.mul ((names.2.add directory.2).add (PolyIn.const 1))).add names.2).add
      (PolyIn.const 1)
  refine pts_rounds (fun i => tick f (Q i) (B i))
    (pts_tick hf (pts_up q) (pts_up b) PTS.snd) (pts_start q b) (pts_orderSize q) size ?_
  intro i s
  dsimp only [tick]
  cases decide ((exits f (Q i).1 (B i) s).length = 0) with
  | false => exact Or.inl rfl
  | true => exact Or.inr (grow_size f (Q i) (B i) s)

theorem pts_improve (hf : PTS M f) :
    PTS M fun z : Input × Bank => improve f z.1 z.2 := by
  have q : PTS M fun z : Input × Bank => z.1 := PTS.fst
  have hits := pts_exits hf q.fst' PTS.snd (pts_search hf q PTS.snd)
  have a := PTS.getD' hits (PTS.const 0) ((0,false),[])
  exact PTS.cond' (PTS.eq' (PTS.length' hits) (PTS.const 0)) PTS.snd
    (pts_clip (pts_orderSize q) (PTS.cons' a.fst' a.snd'))

theorem pts_finish (hf : PTS M f) : PTS M (finish f) := by
  have n : PTS M fun q : Input => q.1.code.N := pts_orderSize PTS.ident
  have directory := pts_tags (PTS.range' n)
  refine pts_rounds (improve f) (pts_improve hf) (pts_seed hf) n directory.2 ?_
  intro q b
  dsimp only [improve]
  cases decide ((exits f q.1 b (search f q b)).length = 0) with
  | false => exact Or.inr (clip_size q.1.code.N _)
  | true => exact Or.inl rfl

/-- Polynomial time on every raw input, conditional only on the tag test. -/
theorem pts_value (hf : PTS M f) : PTS M (value f) := by
  have n : PTS M fun q : Input => q.1.code.N := pts_orderSize PTS.ident
  exact (PTS.length' (pts_finish hf)).sub
    ((n.sub (PTS.length' PTS.snd.fst')).add (PTS.length' PTS.snd.snd'))

end HasseJump.Clique.Search.Probe.Table
