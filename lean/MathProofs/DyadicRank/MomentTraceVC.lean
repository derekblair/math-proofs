import MathProofs.DyadicRank.MomentTag
import Mathlib.Combinatorics.SetFamily.Shatter

/-! Restriction to distinguishing columns preserves the number of rows.
A shattered set of restricted columns is already shattered by the rows
of the original rectangle. This lets the rank replace the number of
columns in the Sauer–Shelah sum. -/
noncomputable section
namespace DyadicRank.MomentTrace
open Finset
variable {V : Type} [DecidableEq V] {r v : ℕ}

def rows (N : V → List V) (s t : Finset V) :=
  s.image fun x => (N x).toFinset ∩ t

def VC (F : Finset (Finset V)) (v : ℕ) : Prop :=
  ∀ A : Finset V, F.Shatters A → A.card ≤ v

def bound (r v : ℕ) := ∑ i ∈ range (v+1), r.choose i

theorem shatters_subset {F : Finset (Finset V)} {U A : Finset V}
    (h : (F.image fun z => U ∩ z).Shatters A) : A ⊆ U := by
  obtain ⟨y,hy,he⟩ := h (Subset.refl A)
  obtain ⟨z,_,rfl⟩ := mem_image.mp hy
  intro x hx
  have hm : x ∈ A ∩ (U ∩ z) := by rw [he]; exact hx
  exact (mem_inter.mp (mem_inter.mp hm).2).1

theorem shatters_lift {F : Finset (Finset V)} {U A : Finset V}
    (h : (F.image fun z => U ∩ z).Shatters A) : F.Shatters A := by
  intro B hb
  obtain ⟨y,hy,he⟩ := h hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  have hu : A ∩ U = A := by
    ext x
    exact ⟨fun hx => (mem_inter.mp hx).1,fun hx => mem_inter.mpr ⟨hx,shatters_subset h hx⟩⟩
  rw [← inter_assoc,hu] at he
  exact ⟨z,hz,he⟩

theorem image_bound (F : Finset (Finset V)) (U : Finset V) (hu : U.card ≤ r)
    (hv : VC F v) : (F.image fun z => U ∩ z).card ≤ bound r v := by
  let G := F.image fun z => U ∩ z
  have hs : G.shatterer ⊆ (range (v+1)).biUnion (fun i => U.powersetCard i) := by
    intro A ha
    have h : G.Shatters A := mem_shatterer.mp ha
    exact mem_biUnion.mpr ⟨A.card,mem_range.mpr (Nat.lt_succ_of_le (hv A (shatters_lift h))),
      mem_powersetCard.mpr ⟨shatters_subset h,rfl⟩⟩
  calc
    G.card ≤ G.shatterer.card := card_le_card_shatterer G
    _ ≤ ((range (v+1)).biUnion (fun i => U.powersetCard i)).card := card_le_card hs
    _ ≤ ∑ i ∈ range (v+1), (U.powersetCard i).card := card_biUnion_le
    _ ≤ bound r v := by
      unfold bound
      refine sum_le_sum fun i _ => ?_
      rw [card_powersetCard]
      exact Nat.choose_le_choose _ hu

variable [Fintype V]

def columns (N : V → List V) (s t : Finset V) :=
  (MomentTag.selected N s t).image fun i => i.val

theorem restrict_card (N : V → List V) (s t : Finset V) :
    ((rows N s t).image fun z => columns N s t ∩ z).card = (rows N s t).card := by
  refine card_image_iff.mpr ?_
  intro u hu w hw he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
  refine MomentTag.distinguish N s t hx hy ?_
  ext i
  by_cases hi : i ∈ MomentTag.selected N s t
  · have hc : i.val ∈ columns N s t := mem_image_of_mem _ hi
    have hm : i.val ∈ columns N s t ∩ ((N x).toFinset ∩ t) ↔
        i.val ∈ columns N s t ∩ ((N y).toFinset ∩ t) :=
      Iff.of_eq (congrArg (fun z : Finset V => i.val ∈ z) he)
    simpa only [MomentTag.tag,mem_filter,hi,true_and,mem_inter,hc] using hm
  · simp [MomentTag.tag,hi]

theorem count_vc (N : V → List V) (s t : Finset V)
    (hr : (cut (Sparse.host N) s t).rank ≤ r) (hv : VC (rows N s t) v) :
    (rows N s t).card ≤ bound r v := by
  rw [← restrict_card N s t]
  exact image_bound _ _ (card_image_le.trans ((MomentTag.width N s t).trans hr)) hv

end DyadicRank.MomentTrace
