import MathProofs.DyadicRank.MomentDensityAveragePivot
import MathProofs.DyadicRank.MomentTracePower

/-! A common one in every row saves a distinguishing column.
All estimates use the given rectangle, without adjoining a row
or modifying its VC dimension. -/
noncomputable section
namespace DyadicRank.MomentDensity
open Finset
open Sparse (host listing)
open MomentTag (selected incoming)
open MomentTrace (VC bound)
variable {V : Type} [DecidableEq V] [Fintype V]
variable {N : V → List V} {s t : Finset V} {a : V} {r v : ℕ}

theorem common_columns (hs : s.Nonempty) (ha : a ∈ t) (h : ∀ x ∈ s, a ∈ N x) :
    ∃ U : Finset V, U.card+1 ≤ (cut (host N) s t).rank ∧
      ((MomentTrace.rows N s t).image fun z => U ∩ z).card = (MomentTrace.rows N s t).card := by
  let i : t := ⟨a,ha⟩
  have inside (x : V) (hx : x ∈ s) : x ∈ incoming N s t i :=
    mem_filter.mpr ⟨hx,h x hx⟩
  obtain ⟨b,hb⟩ := hs
  obtain ⟨j,hj⟩ := recover_one (incoming N s t) (listing t) i ⟨b,inside b hb⟩
  let U := ((selected N s t).erase j.val).image fun z => z.val
  refine ⟨U,?_,card_image_iff.mpr ?_⟩
  · have hm : j.val ∈ selected N s t := j.property
    have hp : 0 < (selected N s t).card := card_pos.mpr ⟨_,hm⟩
    have hu : U.card ≤ ((selected N s t).erase j.val).card := card_image_le
    refine (Nat.succ_le_succ hu).trans ?_
    rw [card_erase_of_mem hm,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ _ from hp)]
    exact MomentTag.width N s t
  · intro X hX Y hY he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hX
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hY
    have hd (k : selected N s t) (hk : k ≠ j) :
        x ∈ incoming N s t k.val ↔ y ∈ incoming N s t k.val := by
      have hu : k.val.val ∈ U := mem_image_of_mem _ (mem_erase.mpr
        ⟨fun e => hk (Subtype.ext e),k.property⟩)
      have heq : k.val.val ∈ U ∩ ((N x).toFinset ∩ t) ↔
          k.val.val ∈ U ∩ ((N y).toFinset ∩ t) :=
        Iff.of_eq (congrArg (fun z : Finset V => k.val.val ∈ z) he)
      simpa [incoming,hu,hx,hy,k.val.property] using heq
    have hv := hj x (inside x hx) y (inside y hy) hd
    ext z
    by_cases hz : z ∈ t
    · simpa [incoming,hx,hy,hz] using MomentTag.detect (incoming N s t) (listing t)
        x y (fun k hk => hv ⟨k,hk⟩) ⟨z,hz⟩
    · simp [hz]

theorem common_bound (ha : a ∈ t) (h : ∀ x ∈ s, a ∈ N x)
    (hr : (cut (host N) s t).rank ≤ r) (hv : VC (MomentTrace.rows N s t) v) :
    (MomentTrace.rows N s t).card ≤ bound (r-1) v := by
  by_cases hs : s.Nonempty
  · obtain ⟨U,hu,he⟩ := common_columns hs ha h
    rw [← he]
    exact MomentTrace.image_bound _ _ (by omega) hv
  · rw [not_nonempty_iff_eq_empty.mp hs]
    simp [MomentTrace.rows]

theorem common_linear (ha : a ∈ t) (h : ∀ x ∈ s, a ∈ N x)
    (hr : (cut (host N) s t).rank ≤ r) (hv : VC (MomentTrace.rows N s t) 1) :
    (MomentTrace.rows N s t).card ≤ r := by
  by_cases hs : s.Nonempty
  · obtain ⟨U,hu,he⟩ := common_columns hs ha h
    rw [← he]
    refine (MomentTrace.image_bound _ _ (le_refl U.card) hv).trans
      ((MomentTrace.bound_le _ _).trans ?_)
    rw [pow_one]
    exact hu.trans hr
  · rw [not_nonempty_iff_eq_empty.mp hs]
    simp [MomentTrace.rows]

end DyadicRank.MomentDensity
