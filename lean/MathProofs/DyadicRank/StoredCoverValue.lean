import MathProofs.DyadicRank.StoredCoverProgram

/-! The main expression contains one contribution per
nonempty cell. Zero weights require no change of control flow. -/
namespace DyadicRank.StoredCover
open Finset Tape.Formula
open StoredQuot (extend reps reps_spec reduce_rows labels restrict)
open StoredJet (Site)
open MomentTwin (Maps)
open Route (Input)
open Sieve.Pinned.Discovery (prepare images)
variable {n p : ℕ} {N : Input n} {C : Maps n} {R : Type} [CommRing R]

theorem jobs_value (h : C.Valid (loops N)) (hp : 0 < p) (v : Site n p → R) (x : Fin n) :
    let B := loops N
    ((jobs C p (prepare B).1 (restrict B C.right).1 x).map (value (extend C v))).sum =
      ∑ y ∈ (reps C.right).toFinset, cell N C v x y := by
  let B := loops N
  let u := bucket (prepare B).1 (restrict B C.right).1 x
  obtain ⟨hd,ht,he⟩ := touch B C.right x
  have hl : ∀ y, y ∈ u.touched ↔ images u y ≠ [] := (group_indexed _).1.2
  simp only [jobs,List.map_map,Function.comp_def]
  rw [← List.sum_toFinset _ hd]
  trans ∑ y ∈ u.touched.toFinset, cell N C v x y
  · exact sum_congr rfl fun y hy =>
      choice_value h v x y (bucket_spec' B C.right x y).1 (he y (ht hy))
  · refine sum_subset ht ?_
    intro y hy hm
    have hz : images u y = [] :=
      Classical.byContradiction fun hu => hm (List.mem_toFinset.mpr ((hl y).mpr hu))
    have h0 : (images u y).toFinset = ∅ := by simp [hz]
    exact absent h ((he y hy).symm.trans h0) hp v

theorem generate_eq (N : Input n) (hp : 0 < p) (v : Site n p → R) :
    StoredSynth.result (generate N p) v = StoredCut.polynomial N p R v := by
  let B := loops N
  let C := labels B
  refine (StoredBind.program_eq (StoredQuot.sums C p) (body B C p) v).trans ?_
  change value (extend C v) (body B C p) = _
  rw [body,value_collect,reduce_rows _ _ _ (reps_spec _).1]
  refine Eq.trans ?_ (total N B v)
  exact sum_congr rfl fun x _ => jobs_value (valid N) hp v x

end DyadicRank.StoredCover
