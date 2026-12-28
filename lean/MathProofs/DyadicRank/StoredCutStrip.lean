import MathProofs.DyadicRank.StoredCutPool
import MathProofs.DyadicRank.Moments

/-! A short strip represents all values on an oriented rectangle.
Each coordinate has its own price. Restriction preserves that price. -/
noncomputable section
namespace DyadicRank.StoredCut
open Finset Hier
open scoped Classical
variable {I K V : Type} [CommRing K]

def Priced (s t : Finset V) (c : V → ℕ) (w : Strip V (Scalar I K)) :=
  ∀ u ∈ w, (∀ x ∈ s, Can ∅ (c x) (u.1 x)) ∧ (∀ y ∈ t, Can ∅ (c y) (u.2 y))

def Low (s t : Finset V) (c : V → ℕ) (r : ℕ) (A : Kernel V (Scalar I K)) :=
  ∃ w : Strip V (Scalar I K), w.length ≤ r ∧ Priced s t c w ∧
    ∀ x ∈ s, ∀ y ∈ t, entry w x y = A x y

variable {s t s' t' : Finset V} {c : V → ℕ} {r l : ℕ} {A B : Kernel V (Scalar I K)}

theorem Low.restrict (h : Low s t c r A) (hs : s' ⊆ s) (ht : t' ⊆ t) :
    Low s' t' c r A := by
  obtain ⟨w,hw,hp,he⟩ := h
  exact ⟨w,hw,fun u hu => ⟨fun x hx => (hp u hu).1 x (hs hx),
    fun y hy => (hp u hu).2 y (ht hy)⟩,fun x hx y hy => he x (hs hx) y (ht hy)⟩

theorem Low.add (ha : Low s t c r A) (hb : Low s t c l B) : Low s t c (r+l) (A+B) := by
  obtain ⟨w,hw,hp,he⟩ := ha
  obtain ⟨u,hu,hq,hf⟩ := hb
  refine ⟨w ++ u,by rw [List.length_append]; exact Nat.add_le_add hw hu,?_,?_⟩
  · intro v hv
    exact (List.mem_append.mp hv).elim (hp v) (hq v)
  · intro x hx y hy
    simp only [entry_add,he x hx y hy,hf x hx y hy,Pi.add_apply]

theorem Low.widen (h : Low s t c r A) (hr : r ≤ l) : Low s t c l A := by
  obtain ⟨w,hw,hp,he⟩ := h
  exact ⟨w,hw.trans hr,hp,he⟩

theorem Low.congr (h : Low s t c r A) (he : ∀ x ∈ s, ∀ y ∈ t, A x y = B x y) :
    Low s t c r B := by
  obtain ⟨w,hw,hp,hf⟩ := h
  exact ⟨w,hw,hp,fun x hx y hy => (hf x hx y hy).trans (he x hx y hy)⟩

theorem Low.blank (s t : Finset V) (c : V → ℕ) : Low s t c 0 (0 : Kernel V (Scalar I K)) :=
  ⟨[],le_rfl,by simp [Priced],fun _ _ _ _ => rfl⟩

end DyadicRank.StoredCut
