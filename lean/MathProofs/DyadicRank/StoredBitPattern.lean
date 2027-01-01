import MathProofs.DyadicRank.StoredBitMixDelivery
import MathProofs.DyadicRank.Raw
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Option

/-! The two endpoints and p middle roles in the raw-list reference
model. Only middle collisions remain after imposing distinct endpoints
and the two directed edges for each role in a loopless host. -/
noncomputable section
namespace DyadicRank.StoredBit.Pattern
open Finset
open scoped Classical

abbrev Role (p : ℕ) := Option (Option (Fin p))
abbrev Host (n : ℕ) := Fin n → List (Fin n)
abbrev Weight (p n : ℕ) := Role p × Fin n → ℤ
abbrev Label (p n : ℕ) := Role p → Fin n
variable {p n : ℕ}

def mid (i : Fin p) : Role p := some (some i)

def edges (p : ℕ) : Finset (Role p × Role p) :=
  univ.image (fun i : Fin p => (none, mid i)) ∪ univ.image (fun i : Fin p => (mid i, some none))

def images (f : Label p n) := List.ofFn fun i => (f (mid i)).val

def loose (p : ℕ) (N : Host n) :=
  (Raw.maps (edges p) N false).filter fun f => f none ≠ f (some none)

theorem separated {N : Host n} (hN : ∀ x, x ∉ N x) {f : Label p n}
    (hf : f ∈ loose p N) (i : Fin p) :
    f none ≠ f (mid i) ∧ f (some none) ≠ f (mid i) := by
  have h := ((Raw.mem_maps _ _ _ _).mp (mem_filter.mp hf).1).2
  have hu : f (mid i) ∈ N (f none) :=
    h (none, mid i) (mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩))
  have hv : f (some none) ∈ N (f (mid i)) :=
    h (mid i, some none) (mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩))
  exact ⟨fun e => hN _ (e ▸ hu), fun e => hN _ (e ▸ hv)⟩

theorem distinct_iff {N : Host n} (hN : ∀ x, x ∉ N x) {f : Label p n}
    (hf : f ∈ loose p N) : (images f).Nodup ↔ Function.Injective f := by
  rw [images, List.nodup_ofFn]
  constructor
  · intro hin
    have h := (mem_filter.mp hf).2
    have h₀ := fun i => (separated hN hf i).1
    have h₁ := fun i => (separated hN hf i).2
    rintro (_ | (_ | i)) (_ | (_ | j)) he
    · rfl
    · exact (h he).elim
    · exact (h₀ j he).elim
    · exact (h he.symm).elim
    · rfl
    · exact (h₁ j he).elim
    · exact (h₀ i he.symm).elim
    · exact (h₁ i he.symm).elim
    · exact congrArg mid (hin (congrArg Fin.val he))
  · intro h i j he
    exact Option.some.inj (Option.some.inj (h (Fin.ext he)))

theorem tighten {N : Host n} (hN : ∀ x, x ∉ N x) (p : ℕ) :
    (loose p N).filter (fun f => (images f).Nodup) = Raw.maps (edges p) N true := by
  ext f
  rw [mem_filter, Raw.mem_maps]
  constructor
  · rintro ⟨hm, hd⟩
    exact ⟨fun _ => (distinct_iff hN hm).mp hd,
      ((Raw.mem_maps _ _ _ _).mp (mem_filter.mp hm).1).2⟩
  · rintro ⟨hi, he⟩
    have hm : f ∈ loose p N :=
      mem_filter.mpr ⟨(Raw.mem_maps _ _ _ _).mpr ⟨by simp, he⟩,
        fun e => by cases hi rfl e⟩
    exact ⟨hm, (distinct_iff hN hm).mpr (hi rfl)⟩

end DyadicRank.StoredBit.Pattern
