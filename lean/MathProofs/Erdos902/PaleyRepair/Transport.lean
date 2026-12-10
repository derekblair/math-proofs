import MathProofs.Erdos902.PaleyRepair.Statement

/-!
# Transport along equivalences

Pulling a relation back along an equivalence `e : α ≃ β` preserves being a tournament,
Schütte's property `S_k`, and the number of reversed arcs between two relations. These
facts are used twice: to move the deleted vertex to `66 = -1`, and to apply the multiplier
automorphisms of `P₆₇ − 66`.
-/

namespace PaleyRepair

variable {α β : Type*}

/-- Pull a relation on `β` back along `e : α ≃ β`. -/
def pull (e : α ≃ β) (R : β → β → Prop) : α → α → Prop := fun x y => R (e x) (e y)

theorem isTournament_pull (e : α ≃ β) {R : β → β → Prop} (h : IsTournament R) :
    IsTournament (pull e R) where
  irrefl x := h.irrefl (e x)
  asymm x y := h.asymm (e x) (e y)
  total x y hxy := h.total (e x) (e y) (fun h' => hxy (e.injective h'))

theorem hasSchutte_pull_iff (e : α ≃ β) (R : β → β → Prop) (k : ℕ) :
    HasSchutte k (pull e R) ↔ HasSchutte k R := by
  constructor
  · intro h s hs
    obtain ⟨w, hw⟩ := h (s.map e.symm.toEmbedding) (by simpa using hs)
    refine ⟨e w, fun x hx => ?_⟩
    have := hw (e.symm x) (Finset.mem_map_of_mem _ hx)
    simpa [pull] using this
  · intro h s hs
    obtain ⟨w, hw⟩ := h (s.map e.toEmbedding) (by simpa using hs)
    refine ⟨e.symm w, fun x hx => ?_⟩
    have := hw (e x) (Finset.mem_map_of_mem _ hx)
    simpa [pull] using this

theorem card_reversedArcs_pull [Fintype α] [Fintype β] (e : α ≃ β) (R S : β → β → Prop) :
    (reversedArcs (pull e R) (pull e S)).card = (reversedArcs R S).card := by
  classical
  have h : reversedArcs R S =
      (reversedArcs (pull e R) (pull e S)).map (e.prodCongr e).toEmbedding := by
    ext ⟨a, b⟩
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.prodCongr_apply, Prod.exists,
      Prod.map, Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨e.symm a, e.symm b, ?_, by simp, by simp⟩
      rw [mem_reversedArcs] at h ⊢
      simpa [pull] using h
    · rintro ⟨x, y, h, rfl, rfl⟩
      rw [mem_reversedArcs] at h ⊢
      exact h
  rw [h, Finset.card_map]

/-- If `σ` is an automorphism of `R`, pulling `S` back along `σ` keeps the number of arcs of
`R` reversed in `S`. -/
theorem card_reversedArcs_pull_auto [Fintype α] (σ : α ≃ α) (R S : α → α → Prop)
    (hR : ∀ x y, R (σ x) (σ y) ↔ R x y) :
    (reversedArcs R (pull σ S)).card = (reversedArcs R S).card := by
  have : pull σ R = R := funext fun x => funext fun y => propext (hR x y)
  rw [← card_reversedArcs_pull σ R S, this]

end PaleyRepair
