import HasseProbeResume

/-! Probe numbers strictly increase across sample boundaries. Once the
endpoints occur among the spaced gaps, their order is forced. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch
open Replay.Batch Probes
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem chronological (m n : ℕ) : (segment m n).Pairwise (· < ·) := by
  rw [segment,List.pairwise_map]
  refine List.pairwise_lt_range.imp ?_
  intro i j lt
  unfold number
  omega

theorem spacing {ps : List ℕ} {a stop : ℕ}
    (sorted : ps.Pairwise (· < ·)) (bound : ∀ p ∈ ps, p < 196)
    (early : ∀ p ∈ ps, a ≤ lo p) (late : ∀ p ∈ ps, hi p ≤ stop) :
    Issued.Spaced a stop (ranges ps) := by
  induction ps generalizing a with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨before,tail⟩ := List.pairwise_cons.mp sorted
    obtain ⟨_,_,_,_,pos,next,_⟩ := Probes.address p (bound p List.mem_cons_self)
    rw [ranges,List.map_cons,Issued.Spaced]
    refine ⟨early p List.mem_cons_self,pos,late p List.mem_cons_self,?_⟩
    refine ih tail (fun q h => bound q (List.mem_cons_of_mem _ h)) ?_
      (fun q h => late q (List.mem_cons_of_mem _ h))
    intro q hq
    have step := Nat.mul_le_mul_right (width*width) (Nat.succ_le_of_lt (before q hq))
    exact (Nat.succ_le_of_lt next).trans
      (Nat.add_le_add_right (Nat.add_le_add_left step (width*width/3 + width/5)) 1)

theorem in_order {m n limit : ℕ} {cuts : Issued.Ranges}
    (le : m ≤ n) (last : n ≤ 147) (order : Issued.Spaced 0 limit cuts)
    (holes : ∀ p ∈ segment m n, (lo p,hi p) ∈ cuts) :
    (ranges (segment m n)).Sublist cuts := by
  let ys := ranges (segment m n)
  have props := (segment_spec le last).2.2.1
  have spaced : Issued.Spaced 0 limit ys :=
    spacing (chronological m n) (fun p h => (props p h).2.1) (fun _ _ => Nat.zero_le _)
      (fun p h => (order.bounds (holes p h)).2.2)
  have sub (r : ℕ × ℕ) (hr : r ∈ ys) : r ∈ cuts := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact holes p hp
  have eq : ys = cuts.filter (Issued.selectedGap ys) := by
    apply spaced.eq_of_contains (order.select _)
    intro i
    constructor
    · rintro ⟨r,hr,hit⟩
      exact ⟨r,List.mem_filter.mpr ⟨sub r hr,decide_eq_true hr⟩,hit⟩
    · rintro ⟨r,hr,hit⟩
      exact ⟨r,of_decide_eq_true (List.mem_filter.mp hr).2,hit⟩
  change ys.Sublist cuts
  rw [eq]
  exact List.filter_sublist

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch
