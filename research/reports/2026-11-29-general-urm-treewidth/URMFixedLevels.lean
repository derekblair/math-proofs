import URMForcedSelection
import URMCensusSolver

namespace URMForestLift.Reduction.Summary.Bits.Program
open Finset URMTreewidth
open scoped Classical
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
    {G : SimpleGraph V} {a : Input V} {M : Finset (Sym2 V)}

def lengths {b : ℕ} (ps : List (Bundle b)) :=
  ps.flatMap fun p => p.levels.map List.length

def orderLengths (td : NiceTD V) (M : Finset (Sym2 V)) :=
  (Graph.cells td M).toList.map fun ν => ν.numLevels.val

theorem candidates_filter (G : SimpleGraph V) (a : Input V) (z : ℤ) :
    (candidatesAt G a z).toList.Perm
      ((maskedFamily G a).toList.filter fun M => decide (signedWeight a.weight M = z)) := by
  apply (List.perm_ext_iff_of_nodup (nodup_toList _)
    ((nodup_toList _).filter _)).mpr
  intro M
  simp only [List.mem_filter,mem_toList,masked_mem,decide_eq_true_eq,candidatesAt,
    URMUnrank.fiber,mem_filter,mem_univ]
  tauto

theorem filter_blocks {A B : Type} (xs : List A) (p : A → Prop) [DecidablePred p]
    (f : A → List B) :
    (xs.filter fun i => decide (p i)).flatMap f =
      xs.flatMap (fun i => if p i then f i else []) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [h,ih]

theorem lengths_at (h : td.RootValid G t) (hm : IsMatching G M)
    (w : Sym2 V → ℤ) (z : ℤ) :
    ((fixedRuns td t w M).flatMap fun p =>
      if p.weight = z then p.levels.map (fun l => (p.degree,l.length)) else []) =
    if signedWeight w M = z then
      (lengths (fixedRuns td t w M)).map (Prod.mk M.card) else [] := by
  rw [lengths,Blocks.mapped]
  generalize eq : fixedRuns td t w M = xs
  have each : ∀ p ∈ xs, p.weight = signedWeight w M ∧ p.degree = M.card := by
    rw [← eq]
    exact fun _ hp => forced_root h hm hp
  clear eq
  induction xs with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨score,deg⟩ := each p (by simp)
    have tail := ih (fun i hi => each i (List.mem_cons_of_mem _ hi))
    by_cases hit : signedWeight w M = z <;>
      simp only [List.flatMap_cons,tail,score,deg,List.map_map,Function.comp_def,
        hit,if_true,if_false,List.append_nil]

/-- The only remaining unsigned test for a forced matching is a list
of natural numbers. Neither the degree nor the objective is an input
to that comparison. -/
theorem census_by_matching (h : td.RootValid G t)
    (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet) (z : ℤ) :
    (census a t td z).Perm ((candidatesAt G a z).toList.flatMap fun M =>
      (lengths (fixedRuns td t a.weight M)).map (Prod.mk M.card)) := by
  unfold census
  refine (Blocks.transport (partition_runs h req) _).trans ?_
  rw [Blocks.regroup]
  refine List.Perm.trans ?_ (Blocks.transport (candidates_filter G a z) _).symm
  rw [filter_blocks]
  apply Blocks.reindex
  intro M hM
  rw [lengths_at h (masked_mem.mp (mem_toList.mp hM)).1] <;> exact List.Perm.refl _

theorem census_of_lengths (h : td.RootValid G t)
    (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet)
    (levels : ∀ M ∈ maskedFamily G a,
      (lengths (fixedRuns td t a.weight M)).Perm (orderLengths td M)) :
    SameCensus a t td G := by
  intro z
  refine (census_by_matching h req z).trans ?_
  unfold reference
  apply Blocks.reindex
  intro M hM
  have mem := List.mem_filter.mp ((candidates_filter G a z).mem_iff.mp hM)
  have p := (levels M (mem_toList.mp mem.1)).map (Prod.mk M.card)
  simpa only [orderLengths,List.map_map,Function.comp_def] using p

end
end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.candidates_filter
#print axioms URMForestLift.Reduction.Summary.Bits.Program.filter_blocks
#print axioms URMForestLift.Reduction.Summary.Bits.Program.lengths_at
#print axioms URMForestLift.Reduction.Summary.Bits.Program.census_by_matching
#print axioms URMForestLift.Reduction.Summary.Bits.Program.census_of_lengths
