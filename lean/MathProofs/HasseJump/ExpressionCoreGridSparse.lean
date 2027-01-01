import MathProofs.HasseJump.ExpressionCoreGridRecover

/-! # A fixed fraction of the hard supports suffices

Try all short traces at the old exponent. Separately allow a larger
rank list at a second fixed exponent. Of the remaining supports, only
those at a single phase of the binary forks need hints. The machine
does not receive the phase, the supports, or a tree.
-/

namespace HasseJump.Clique.Search.Cores.Traces.Grid
open HasseTreedepth Param Finset
open Profiles (width target)
open Exterior (Fast Tapes fast_input)
open Cuts.Numeric (Masks)

variable (d : Bool) (e l b r : ℕ)

def Needs (p : Poset) (S : Finset (Fin p.code.N)) :=
  Hard p (allowance d e p) l S ∧
    allowance d b p < mass p (Probe.cutRank (target false p) S)

def Layer (p : Poset) (H : Hints) :=
  ∃ t : Term (Fin p.code.N) (Fin (width d p)), t.Presents d (target d p) ∧
    ∃ i ≤ r, (r+1)*(marks r t i).card ≤ p.code.N - 1 ∧
      ∀ S ∈ marks r t i, Needs d e l b p S → Identifies p (allowance d e p) H S

def SparseHelp (M : CostModel) (A : Poset → Prop) :=
  ∃ H : Poset → Hints, Fast M d A H ∧ ∀ p, A p → Layer d e l b r p (H p)

def seeds (H : Poset → Hints) (p : Poset) : Masks :=
  partialGuide d e (fun q => automatic l q ++ H q) p ++
    partialGuide d b (fun _ => []) p

theorem fill {p : Poset} {H : Poset → Hints} {S : Finset (Fin p.code.N)}
    (give : Needs d e l b p S → Identifies p (allowance d e p) (H p) S) :
    Exterior.Listed (seeds d e l b H p) S := by
  by_cases big : allowance d b p < mass p (Probe.cutRank (target false p) S)
  · exact List.mem_append_left _ (recover (positive d e p)
      (extend_hints fun hard => give ⟨hard,big⟩))
  exact List.mem_append_right _ (recover (positive d b p)
    (no_hint (L := []) (le_of_not_gt big)))

variable {A : Poset → Prop} {M : CostModel}

theorem generated {H : Poset → Hints} (gen : Fast M d A H) :
    Fast M d A (fun p => expand p.code.N (seeds d e l b H p) r) := by
  have start := fast_input M d A
  have join : PTS M fun z : Hints × Hints => z.1 ++ z.2 := PTS.append' PTS.fst PTS.snd
  have a := partial_time d e (((start.post (pts_automatic l)).pair gen).post join)
  have c := partial_time d b (start.post (PTS.const []))
  have both : Fast M d A (seeds d e l b H) := (a.pair c).post (PTS.append' PTS.fst PTS.snd)
  exact ((start.post (pts_posetCode.comp pts_N)).pair both).post (pts_expand r)

theorem sparse_iff :
    Tapes M d A id ↔ SparseHelp d e l b r M A := by
  constructor
  · intro h
    obtain ⟨H,cost,solve⟩ := (help_iff d e l M A).mp h
    refine ⟨H,cost,fun p hp => ?_⟩
    obtain ⟨t,pres,g⟩ := solve p hp
    obtain ⟨i,hi,count⟩ := sparse r pres.1
    have full : t.verts = univ := eq_univ_of_forall pres.2.1
    rw [full,card_univ,Fintype.card_fin] at count
    exact ⟨t,pres,i,hi,count,fun _ m need => marked m _ g need.1⟩
  rintro ⟨H,gen,ok⟩
  refine Exterior.Guides.tapes ⟨_,generated d e l b r gen,fun p hp => ?_⟩
  obtain ⟨t,pres,i,hi,_,give⟩ := ok p hp
  exact ⟨t,(rebuild hi (fun S m => fill d e l b (H := H) (give S m))).2,pres⟩

def residual (p : Poset) :=
  remains d e l p ∧ allowance d b p < mass p (width d p)

/-- On a residual input the second allowance is exceeded at the
minimum. In particular, any applicable radius bound excludes it. -/
theorem reduced_iff (M : CostModel) :
    Tapes M d (fun _ => True) id ↔ SparseHelp d e l b r M (residual d e l b) := by
  rw [← sparse_iff]
  constructor
  · rintro ⟨w,gen,ok⟩
    exact ⟨w,restrict_fast gen (fun _ _ => trivial),fun p _ => ok p trivial⟩
  rintro ⟨w,gen,ok⟩
  have sub : ∀ p, Reduced (widen d e l b 0) p → residual d e l b p := by
    intro p hp
    obtain ⟨miss,big⟩ := widen_miss d e l b 0 hp.2.2
    exact ⟨⟨hp.1,hp.2.1,miss⟩,big⟩
  exact (reduction (widen_sound d e l b 0) (widen_time d e l b 0 M)).mpr
    ⟨w,restrict_fast gen sub,fun p hp => ok p (sub p hp)⟩

theorem unassisted (M : CostModel) :
    Tapes M d (fun p => Layer d e l b r p []) id := by
  refine (sparse_iff d e l b r).mpr ⟨fun _ => [],
    (fast_input M d _).post (PTS.const []),fun _ h => h⟩

end HasseJump.Clique.Search.Cores.Traces.Grid
