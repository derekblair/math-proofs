import MathProofs.HasseJump.ExpressionCutRows

/-! # Numbering the exterior rows of one support

Number the pairs of outgoing and incoming lists in the order of their
last occurrences. On a valid support equality of these numbers detects
exactly equality of exterior rows. The cost bound permits arbitrary lists.
-/

namespace HasseJump.Clique.Search.Exterior
open HasseTreedepth Param
open Cuts.Numeric (code inside profile_eq encodePair faithful count_eq pts_profile pts_distinct)

def index (d : Bool) (p : Poset) (s : List ℕ) (i : ℕ) :=
  (s.map (Cuts.Numeric.profile d p s)).dedup.idxOf (Cuts.Numeric.profile d p s i)

variable (d : Bool) (p : Poset) (S : Finset (Fin p.code.N)) {x y : Fin p.code.N}

private theorem present (hx : x ∈ S) :
    Cuts.Numeric.profile d p (code S) x.val ∈ ((code S).map (Cuts.Numeric.profile d p (code S))).dedup :=
  List.mem_dedup.mpr (List.mem_map.mpr ⟨x.val,(inside S x).mpr hx,rfl⟩)

theorem index_lt (hx : x ∈ S) :
    index d p (code S) x.val < Cuts.load (Profiles.target d p) S := by
  rw [← count_eq d p S]
  exact List.idxOf_lt_length_iff.mpr (present d p S hx)

theorem index_eq (hx : x ∈ S) (hy : y ∈ S) :
    index d p (code S) x.val = index d p (code S) y.val ↔
      Cuts.row (Profiles.target d p) S x = Cuts.row (Profiles.target d p) S y := by
  have inj : Function.Injective (@encodePair p.code.N) := by
    intro a b h
    exact Prod.ext (faithful (congrArg Prod.fst h)) (faithful (congrArg Prod.snd h))
  have eq : Cuts.Numeric.profile d p (code S) x.val = Cuts.Numeric.profile d p (code S) y.val ↔
      Cuts.row (Profiles.target d p) S x = Cuts.row (Profiles.target d p) S y := by
    rw [profile_eq,profile_eq,inj.eq_iff]
  exact Iff.trans ⟨(List.idxOf_inj (present d p S hx)).mp,
    fun h => ((List.idxOf_inj (present d p S hy)).mpr h.symm).symm⟩ eq

private abbrev Lists := List ℕ × List ℕ

private def equal (a b : Lists) := eqN a.1 b.1 && eqN a.2 b.2

private theorem address (xs : List Lists) (r : Lists) :
    xs.idxOf r = (xs.map fun x => (equal x r).toNat).idxOf 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have eq : equal x r = true ↔ x = r := by
      simp only [equal,Bool.and_eq_true,eqN_iff,Prod.ext_iff]
    rw [List.map_cons]
    by_cases h : x = r
    · rw [eq.mpr h,h,Bool.toNat_true,List.idxOf_cons_self,List.idxOf_cons_self]
    · rw [Bool.eq_false_iff.mpr (mt eq.mp h),Bool.toNat_false,List.idxOf_cons_ne _ h,
        List.idxOf_cons_ne _ (show (0 : ℕ) ≠ 1 by decide),ih]

theorem pts_index {M : CostModel} (d : Bool) :
    PTS M fun q : (Poset × List ℕ) × ℕ => index d q.1.1 q.1.2 q.2 := by
  let Q := (Poset × List ℕ) × ℕ
  have rows : PTS M fun a : Poset × List ℕ => (a.2.map (Cuts.Numeric.profile d a.1 a.2)).dedup :=
    (PTS.map₂ (F := fun a : Poset × List ℕ => Cuts.Numeric.profile d a.1 a.2)
      PTS.snd (pts_profile d)).comp pts_distinct
  have goal : PTS M fun q : Q => Cuts.Numeric.profile d q.1.1 q.1.2 q.2 := pts_profile d
  have bit : PTS M fun z : Q × Lists => equal z.2 (Cuts.Numeric.profile d z.1.1.1 z.1.1.2 z.1.2) :=
    (pts_eqN PTS.snd.fst' (pts_up goal.fst')).and' (pts_eqN PTS.snd.snd' (pts_up goal.snd'))
  have num : PTS M Bool.toNat := PTS.ident.recode fun _ => rfl
  have flags := PTS.map₂ (F := fun (q : Q) r => (equal r (Cuts.Numeric.profile d q.1.1 q.1.2 q.2)).toNat)
    (pts_up rows) (bit.comp num)
  exact (Certificate.pts_idx flags (PTS.const 1)).of_eq fun _ => address _ _

end HasseJump.Clique.Search.Exterior
