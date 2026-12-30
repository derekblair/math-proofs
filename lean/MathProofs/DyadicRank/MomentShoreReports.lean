import MathProofs.DyadicRank.MomentShoreSites
import MathProofs.DyadicRank.MomentTag

/-! Empty reports are canonical. In particular a call sending all
roles to one child has a single report, independently of the rank. -/
noncomputable section
namespace DyadicRank.MomentShore
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]
variable {A B C : Finset I} {s t : Finset V} {N : V → List V}

def colors (N : V → List V) (s t : Finset V) (B C : Finset I) :=
  if B = ∅ ∨ C = ∅ then {∅} else
    insert ∅ ((s.image fun x => (N x).toFinset ∩ t) ∪ (t.image fun x => (N x).toFinset ∩ s))

theorem blank (N : V → List V) (s t : Finset V) (B C : Finset I) :
    ∅ ∈ colors N s t B C := by
  unfold colors
  split <;> simp

variable [Fintype I]

def slates (N : V → List V) (s t : Finset V) (B C : Finset I) :=
  univ.image fun a : I → ↥(colors N s t B C) =>
    fun i => if i ∈ B ∪ C then (a i).val else ∅

theorem inactive {u : I → Finset V} (hu : u ∈ slates N s t B C) {i : I}
    (hi : i ∉ B ∪ C) : u i = ∅ := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp hu
  exact ite_eq_right hi

theorem listed {f : I → V} (hl : ∀ i ∈ B, f i ∈ s) (hr : ∀ i ∈ C, f i ∈ t) :
    report N s t B C f ∈ slates N s t B C := by
  have h (i : I) : report N s t B C f i ∈ colors N s t B C := by
    by_cases hb : i ∈ B
    · have hn : B ≠ ∅ := nonempty_iff_ne_empty.mp ⟨i,hb⟩
      by_cases hc : C = ∅
      · simp [report,hb,tint,colors,hc]
      · rw [report,ite_eq_left hb,tint,ite_eq_right hc,colors,ite_eq_right (not_or.mpr ⟨hn,hc⟩)]
        exact mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (hl i hb)))
    · rw [report,ite_eq_right hb]
      by_cases hc : i ∈ C
      · have hn : C ≠ ∅ := nonempty_iff_ne_empty.mp ⟨i,hc⟩
        by_cases he : B = ∅
        · simp [hc,tint,colors,he]
        · rw [ite_eq_left hc,tint,ite_eq_right he,colors,ite_eq_right (not_or.mpr ⟨he,hn⟩)]
          exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (hr i hc)))
      · rw [ite_eq_right hc]
        exact blank _ _ _ _ _
  refine mem_image.mpr ⟨fun i => ⟨_,h i⟩,mem_univ _,?_⟩
  funext i
  by_cases hi : i ∈ B ∪ C
  · exact ite_eq_left hi
  · have hb : i ∉ B := fun he => hi (mem_union_left _ he)
    have hc : i ∉ C := fun he => hi (mem_union_right _ he)
    rw [ite_eq_right hi,report,ite_eq_right hb,ite_eq_right hc]

theorem slate_bound (N : V → List V) (s t : Finset V) (B C : Finset I) :
    (slates N s t B C).card ≤ (colors N s t B C).card ^ Fintype.card I := by
  unfold slates
  refine card_image_le.trans_eq ?_
  rw [card_univ,Fintype.card_fun,Fintype.card_coe]

theorem only_blank (N : V → List V) (s t : Finset V) (h : B = ∅ ∨ C = ∅) :
    (slates N s t B C).card ≤ 1 := by
  simpa only [colors,ite_eq_left h,card_singleton,one_pow] using slate_bound N s t B C

def fan (k r : ℕ) := (2^r + 2^r + 1)^k

theorem fan_le [Fintype V] {r : ℕ} (h : (cut (Sparse.host N) s t).rank ≤ r)
    (g : (cut (Sparse.host N) t s).rank ≤ r) (B C : Finset I) :
    (slates N s t B C).card ≤ fan (Fintype.card I) r := by
  refine (slate_bound _ _ _ _ _).trans (Nat.pow_le_pow_left ?_ _)
  unfold colors
  split
  · rw [card_singleton]
    exact Nat.le_add_left _ _
  · exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_union_le _ _).trans
      (Nat.add_le_add ((MomentTag.count_le N s t).trans (Nat.pow_le_pow_right (by decide) h))
        ((MomentTag.count_le N t s).trans (Nat.pow_le_pow_right (by decide) g)))))

end DyadicRank.MomentShore
