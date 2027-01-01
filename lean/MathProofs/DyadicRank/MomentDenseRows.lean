import MathProofs.DyadicRank.MomentDensePairs

/-! One shore distinguishes every row on the other by its unique
missing column. All rows are nonempty when both sides have size at least two. -/
noncomputable section
namespace DyadicRank.MomentDense
open Finset
variable {n : ℕ} {s t : Finset (Fin n)} {f : Fin n → Fin n}

theorem across (hd : Disjoint s t) {x : Fin n} (hx : x ∈ s) :
    (host f x).toFinset ∩ t = t.erase (f x) := by
  rw [host,toList_toFinset]
  ext y
  rw [neighbors,mem_inter,mem_erase,mem_erase,mem_erase]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
    ⟨⟨h.1,fun e => disjoint_left.mp hd hx (e ▸ h.2),mem_univ _⟩,h.2⟩⟩

theorem count (hd : Disjoint s t) (hi : Function.Injective f)
    (hf : ∀ x ∈ s, f x ∈ t) : (MomentTrace.rows (host f) s t).card = s.card := by
  unfold MomentTrace.rows
  apply card_image_iff.mpr
  intro x hx y hy he
  change (host f x).toFinset ∩ t = (host f y).toFinset ∩ t at he
  rw [across hd hx,across hd hy] at he
  apply hi
  by_contra h
  have hm : f x ∈ t.erase (f y) := mem_erase.mpr ⟨h,hf x hx⟩
  rw [← he] at hm
  exact (mem_erase.mp hm).1 rfl

theorem nonblank (hd : Disjoint s t) (ht : 2 ≤ t.card)
    (hf : ∀ x ∈ s, f x ∈ t) {u : Finset (Fin n)} (hu : u ∈ MomentTrace.rows (host f) s t) :
    u.Nonempty ∧ u ⊆ t := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  rw [across hd hx]
  refine ⟨card_pos.mp ?_,erase_subset _ _⟩
  rw [card_erase_of_mem (hf x hx)]
  omega

theorem palette (hd : Disjoint s t) (hs : 2 ≤ s.card) (ht : 2 ≤ t.card)
    (hf : MomentObstruction.Paired f s t) :
    (MomentObstruction.alphabet (host f) s t).card = s.card + t.card + 1 := by
  have hl := fun {u} (hu : u ∈ MomentTrace.rows (host f) s t) => nonblank hd ht hf.across hu
  have hr := fun {u} (hu : u ∈ MomentTrace.rows (host f) t s) => nonblank hd.symm hs hf.back hu
  have hu : Disjoint (MomentTrace.rows (host f) s t) (MomentTrace.rows (host f) t s) := by
    refine disjoint_left.mpr fun u h g => ?_
    obtain ⟨y,hy⟩ := (hl h).1
    exact disjoint_left.mp hd ((hr g).2 hy) ((hl h).2 hy)
  have hz : ∅ ∉ MomentTrace.rows (host f) s t ∪ MomentTrace.rows (host f) t s := by
    intro h
    rcases mem_union.mp h with h | h
    · exact nonempty_iff_ne_empty.mp (hl h).1 rfl
    · exact nonempty_iff_ne_empty.mp (hr h).1 rfl
  rw [MomentObstruction.alphabet,card_insert_of_notMem hz,card_union_of_disjoint hu,
    count hd hf.turn.injective hf.across,count hd.symm hf.turn.injective hf.back]

end DyadicRank.MomentDense
