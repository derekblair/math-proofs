import MathProofs.DyadicRank.StoredWalkCover
import MathProofs.DyadicRank.StoredBitTerms
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option
import Mathlib.Data.List.OfFn

/-! Match the endpoint numbers and ordered middle positions with the
nested options of the graph interface. Read each word as stored. -/
noncomputable section
namespace DyadicRank.StoredWalk
open StoredBit Finset
variable {p n : ℕ}

def unnumber (p : ℕ) : Fin (p+2) ≃ Pattern.Role p :=
  (finSuccEquiv (p+1)).trans (Equiv.optionCongr (finSuccEquiv p))

def label (f : Pattern.Label p n) : Label p n := f ∘ unnumber p
def weights (z : Pattern.Weight p n) (i : Site p n) := z (unnumber p i.1, i.2)
def slot (j : Pattern.Role p × Fin n) : Site p n := ((unnumber p).symm j.1, j.2)

theorem ends_label (f : Pattern.Label p n) :
    label f (left p) = f none ∧ label f (right p) = f (some none) ∧
    ∀ i, label f (role i) = f (Pattern.mid i) := by
  have h₀ : left p = (0 : Fin (p+2)) := rfl
  have h₁ : right p = (0 : Fin (p+1)).succ := rfl
  have h₂ (i : Fin p) : role i = i.succ.succ := rfl
  simp only [h₀, h₁, h₂, label, unnumber, Pattern.mid, Function.comp_apply,
    Equiv.trans_apply, finSuccEquiv_zero, finSuccEquiv_succ]
  simp

theorem slot_label (f : Pattern.Label p n) (j : Pattern.Role p × Fin n) :
    label f (slot j).1 = f j.1 := by simp [slot, label]

theorem compatible_iff (a : List ℕ) (ha : a.length = p) (f : Pattern.Label p n) :
    Mix.Compatible a (Pattern.images f) ↔
      ∀ i j, color a i = color a j → f (Pattern.mid i) = f (Pattern.mid j) := by
  let c := (color a : Fin p → ℕ)
  let g := fun i => (f (Pattern.mid i)).val
  have hc : List.ofFn c = a := by
    apply List.ext_getElem (by simp [ha])
    intro i _ hi
    simp [c, color, hi]
  have he (e : ℕ → ℕ) : a.map e = Pattern.images f ↔ g = e ∘ c := by
    conv => lhs; lhs; rw [← hc]
    rw [List.map_ofFn, Pattern.images, List.ofFn_inj, eq_comm]
  unfold Mix.Compatible
  simp only [he, ← Function.factorsThrough_iff]
  exact ⟨fun h i j hij => Fin.ext (h hij), fun h i j hij => congrArg Fin.val (h i j hij)⟩

theorem loose_iff (N : Graph n) (f : Pattern.Label p n) :
    f ∈ Pattern.loose p N ↔ f none ≠ f (some none) ∧
      ∀ i, f (Pattern.mid i) ∈ N (f none) ∧ f (some none) ∈ N (f (Pattern.mid i)) := by
  rw [Pattern.loose, mem_filter, Raw.mem_maps]
  constructor
  · rintro ⟨⟨_,h⟩, hd⟩
    exact ⟨hd, fun i => ⟨h (none, Pattern.mid i)
      (mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)),
      h (Pattern.mid i, some none) (mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩))⟩⟩
  · rintro ⟨hd,h⟩
    refine ⟨⟨by simp, ?_⟩, hd⟩
    intro e he
    rcases mem_union.mp he with hx | hx <;> obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    · exact (h i).1
    · exact (h i).2

theorem grouped_iff (N : Graph n) (a : List ℕ) (ha : a.length = p)
    (j : Pattern.Role p × Fin n) (f : Pattern.Label p n) :
    f ∈ Pattern.grouped (Pattern.atSite N j) a ↔
      accepts N a (label f) ∧ label f (slot j).1 = (slot j).2 := by
  obtain ⟨hl,hr,hm⟩ := ends_label f
  simp only [Pattern.grouped, Pattern.atSite, Raw.pinned, mem_filter, loose_iff,
    compatible_iff _ ha, accepts, hl, hr, hm, slot_label]
  exact ⟨fun ⟨⟨⟨hd,he⟩,hj⟩,hc⟩ => ⟨⟨hd,he,hc⟩,hj⟩,
    fun ⟨⟨hd,he,hc⟩,hj⟩ => ⟨⟨⟨hd,he⟩,hj⟩,hc⟩⟩

end DyadicRank.StoredWalk
