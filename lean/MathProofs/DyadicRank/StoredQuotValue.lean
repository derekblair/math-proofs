import MathProofs.DyadicRank.StoredQuotBody

/-! For positive arity a missing bucket contributes zero, even
when some of the supplied weights vanish or cancel. -/
namespace DyadicRank.StoredQuot
open Finset Tape.Formula
open StoredJet (Site)
open Route (Input)
open MomentTwin (Maps)
open Sieve.Pinned (allowed)
open Sieve.Pinned.Discovery (images group_indexed prepare ids)
variable {n p : ℕ} {N : Input n} {R : Type} [CommRing R]

theorem jobs_value (N : Input n) (C : Maps n) (hp : 0 < p) (v : Site n p → R) (x : Fin n) :
    ((jobs p (prepare N).1 (restrict N C.right).1 x).map (value (extend C v))).sum =
      ∑ y ∈ (reps C.right).toFinset, block N C v x y := by
  let u := bucket (prepare N).1 (restrict N C.right).1 x
  obtain ⟨hd,ht,he⟩ := touch N C.right x
  have hl : ∀ y, y ∈ u.touched ↔ images u y ≠ [] := (group_indexed _ _).1.2
  simp only [jobs,List.map_map,Function.comp_def]
  rw [← List.sum_toFinset _ hd]
  trans ∑ y ∈ u.touched.toFinset, block N C v x y
  · refine sum_congr rfl fun y hy => ?_
    rw [piece_value C v (.inr (false,x)) (.inr (true,y)) (bucket_spec' N C.right x y).1 (he y (ht hy))]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (row_value v false C.left x)
      (row_value v true C.right y)) rfl
  · refine sum_subset ht ?_
    intro y hy hm
    have hz : images u y = [] :=
      Classical.byContradiction fun h => hm (List.mem_toFinset.mpr ((hl y).mpr h))
    have h0 : (images u y).toFinset = ∅ := by simp [hz]
    have hem : allowed N x y = ∅ := (he y hy).symm.trans h0
    rw [block,hem,empty_middle hp,mul_zero]

theorem main_value (hn : ∀ x, x ∉ N x) (hp : 0 < p) (v : Site n p → R) :
    value (extend (labels N) v) (main N (labels N) p) = StoredCut.polynomial N p R v := by
  let C := labels N
  let b := (prepare N).1
  have he (x : Fin n) : value (extend C v) (correction p b x) = raw N v x x :=
    piece_value C v (.inl (.inl false,x)) (.inl (.inl true,x)) (back_spec N x).1 (back_spec N x).2
  simp only [main,value,ite_true,Bool.false_eq_true,ite_false,value_collect,id_eq,
    Int.cast_neg,Int.cast_one,mul_neg_one]
  rw [reduce_rows _ _ _ (reps_spec _).1,← List.sum_toFinset _ (List.nodup_finRange n),ids]
  unfold C b at he
  simp_rw [jobs_value N (labels N) hp v,he]
  rw [regroup hn v,← sub_eq_add_neg,subtract_diagonal]

theorem generate_eq (hn : ∀ x, x ∉ N x) (hp : 0 < p) (v : Site n p → R) :
    StoredSynth.result (generate N p) v = StoredCut.polynomial N p R v :=
  (StoredBind.program_eq (sums (labels N) p) (main N (labels N) p) v).trans (main_value hn hp v)

end DyadicRank.StoredQuot
