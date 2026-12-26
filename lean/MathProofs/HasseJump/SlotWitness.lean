import MathProofs.HasseJump.SlotTables
import MathProofs.HasseJump.DagAnswer
import MathProofs.HasseJump.Realization

/-! # From a cardinality index to a selection and a realizing list -/

namespace HasseJump.Clique.Slots
open Finset HasseTreedepth PrefixRank
open scoped Classical
noncomputable section

variable {V K : Type} [DecidableEq V] [Fintype V] [DecidableEq K]

def subsetAt (xs : List V) (t : Term V K) (j i : ℕ) :=
  recover (t.edgeBit true) xs (unrank (query t j) (questions xs) [] i)

def listAt (xs : List V) (lt : V → V → Prop) [DecidableRel lt] (t : Term V K) (i : ℕ) :=
  Refinement.realize xs (fun x y => decide (lt x y)) (t.edgeBit true)
    (subsetAt xs t (Extrema.best t) i)

variable {xs : List V} {C : V → V → Bool} {t : Term V K}

theorem indices (all : ∀ x, x ∈ xs) (h : t.Presents true (fun x y => C x y = true))
    (d : V → ℕ) (hd : ∀ x y, C x y = true → d x < d y) (j : ℕ) :
    let r := fun S => PrefixRank.rank bit (query t j) S (questions xs) []
    (∀ S ∈ atSize C j, r S < query t j [] ∧ subsetAt xs t j (r S) = S) ∧
    ∀ i, i < query t j [] → subsetAt xs t j i ∈ atSize C j ∧ r (subsetAt xs t j i) = i := by
  have ok : ∀ S ∈ atSize C j, Feasible C S := fun _ m => (mem_filter.mp (mem_filter.mp m).1).2
  have eq : t.edgeBit true = C := funext fun x => funext fun y =>
    Bool.eq_iff_iff.mpr ((Term.edgeBit_iff t true x y).trans (h.2.2 x y))
  have sep := questions_separate all _ ok
  obtain ⟨forward,back⟩ := PrefixRank.inverse bit (atSize C j) (query t j)
    (query_eq h d hd j) (questions xs) sep
  constructor
  · intro S hS
    obtain ⟨lt,read⟩ := forward S hS
    refine ⟨lt,?_⟩
    rw [subsetAt,eq,read,recover_eq all (ok S hS)]
  · intro i hi
    obtain ⟨S,hS,ri,read⟩ := back i hi
    have e : subsetAt xs t j i = S := by rw [subsetAt,eq,read,recover_eq all (ok S hS)]
    rw [e]
    exact ⟨hS,ri⟩

variable {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt]

omit [IsStrictOrder V lt] in
private theorem as_bits (h : t.Presents true (Covers lt)) :
    t.Presents true (fun x y => coversB lt x y = true) :=
  ⟨h.1,h.2.1,fun x y => (h.2.2 x y).trans (coversB_eq_true lt).symm⟩

theorem nonempty_top (h : t.Presents true (Covers lt)) :
    0 < query t (Extrema.best t) [] := by
  obtain ⟨d,hd⟩ := coversB_labelable (lt := lt)
  obtain ⟨S,ok,sz⟩ := exists_feasible_of_maxBumps (lt := lt)
  rw [query_eq (as_bits h) d hd,fiber_nil,Extrema.best_eq h]
  exact card_pos.mpr ⟨S,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ok⟩,sz⟩⟩

theorem listAt_correct (nd : xs.Nodup) (all : ∀ x, x ∈ xs)
    (h : t.Presents true (Covers lt)) {i : ℕ} (hi : i < query t (Extrema.best t) []) :
    listAt xs lt t i ∈ minJumpExts (R := lt) univ ∧
      ∀ x y, subsetAt xs t (Extrema.best t) i x y = true →
        selOf lt (posUnder (listAt xs lt t i)) x y = true := by
  obtain ⟨d,hd⟩ := coversB_labelable (lt := lt)
  have m := ((indices all (as_bits h) d hd (Extrema.best t)).2 i hi).1
  let S := subsetAt xs t (Extrema.best t) i
  have ok : Feasible (coversB lt) S := (mem_filter.mp (mem_filter.mp m).1).2
  have size : cardRel S = maxBumps (R := lt) univ := (mem_filter.mp m).2.trans (Extrema.best_eq h)
  have eq : t.edgeBit true = coversB lt := funext fun x => funext fun y =>
    Bool.eq_iff_iff.mpr ((Term.edgeBit_iff t true x y).trans ((as_bits h).2.2 x y))
  have good : listAt xs lt t i ∈ exts lt univ ∧
      ∀ x y, S x y = true → selOf lt (posUnder (listAt xs lt t i)) x y = true := by
    rw [listAt,eq]
    exact Refinement.realize_correct xs nd all ok
  refine ⟨mem_minJumpExts.mpr ⟨good.1,le_antisymm (bumps_le_maxBumps good.1) ?_⟩,good.2⟩
  rw [bumps_eq_card (mem_exts.mp good.1).1
    (fun x => ((mem_exts.mp good.1).2.1 x).mpr (mem_univ x)),
    ← size,cardRel_eq_card_tailsOf _ ok.2.1]
  apply card_le_card
  intro x hx
  obtain ⟨y,xy⟩ := mem_tailsOf.mp hx
  exact mem_filter.mpr ⟨mem_univ _,y,(selOf_eq_true lt).mp (good.2 x y xy)⟩

/-- The input syntax may include shortcuts. Index zero always exists,
even for the empty order. -/
theorem dag_witness (nd : xs.Nodup) (all : ∀ x, x ∈ xs) (valid : t.Valid)
    (full : ∀ x, x ∈ t.verts) (acyclic : ∀ x, ¬ Relation.TransGen (t.edge true) x x) :
    let R := fun x y => Dag.path xs t x y = true
    listAt xs R (Dag.fromTerm xs t) 0 ∈ minJumpExts (R := R) univ := by
  letI := Dag.strict all t acyclic
  have h := (Dag.fromTerm_correct all valid full acyclic).1
  exact (listAt_correct nd all h (nonempty_top h)).1

end
end HasseJump.Clique.Slots
