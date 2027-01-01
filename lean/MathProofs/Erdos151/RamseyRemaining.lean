import MathProofs.Erdos151.RamseyCritical

/-! The 34-vertex input concerns only minimal graphs, independently
of any labels. The other inputs exclude graphs up to renumbering. -/
open Finset
namespace Erdos151

variable {q d : ℕ} {E : Fin q → Fin q → Bool} {L : Fin q → Finset (Fin d)}

def Listed (C : List ((Fin q → Fin q → Bool) × ExtensionCert q d))
    (X : Fin q → Finset (Fin q)) : Prop :=
  ∃ e ∈ C, ∃ p, Represents X e.1 p

/-- The conflict graph can be filtered before trying label sets.
Each forced pair chooses just one mark. At degree eight the choice
is forced even when the partner changes. -/
def ColorableNeeds (d : ℕ) (X : Fin q → Finset (Fin q)) : Prop :=
  let P := {t : Fin q × Fin q // need (reindexed X (Equiv.refl _)) t.1 t.2 = true}
  let ends := fun t : P => [t.val.1,t.val.2]
  ∃ f : P → Fin d, ∀ s t : P,
    (conflicts (reindexed X (Equiv.refl _)) (ends s) (ends t) = true → f s ≠ f t) ∧
    ∀ x ∈ ends s, x ∈ ends t → (X x).card = 8 → f s = f t

set_option synthInstance.maxSize 2048 in
theorem needs_of_layer {X : Fin q → Finset (Fin q)} {lo a b : ℕ}
    (h : layerTest 9 lo 30 a b X L = true) : ColorableNeeds d X := by
  let p := Equiv.refl (Fin q)
  have copy : Represents X (reindexed X p) p := fun _ _ => ⟨of_decide_eq_true,decide_eq_true⟩
  have r := rules_of_layer h copy
  let P := {t : Fin q × Fin q // need (reindexed X p) t.1 t.2 = true}
  choose f hf using fun t : P => r.pair _ _ t.property
  have both (s : P) : ∀ x ∈ [s.val.1,s.val.2], f s ∈ L x := by
    intro x m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact (hf s).1
    · exact (hf s).2
  refine ⟨f,fun s t => ⟨r.different (both s) (both t),?_⟩⟩
  intro x m n e
  unfold layerTest at h
  rw [decide_eq_true_eq] at h
  have := (h.1 x).2.2.2.1
  have one : (L x).card ≤ 1 := by omega
  exact card_le_one_iff.mp one (both s x m) (both t x n)

def UnlistedTest (C : List ((Fin q → Fin q → Bool) × ExtensionCert q d))
    (lo a b : ℕ) : Prop :=
  ∀ X, ResidualGraph a b X → ¬ Listed C X → ColorableNeeds d X →
    ∀ L : Fin q → Finset (Fin d), layerTest 9 lo 30 a b X L = false

theorem listed_or_remaining {C : List ((Fin q → Fin q → Bool) × ExtensionCert q d)}
    {lo a b : ℕ} (checked : C.all (fun e => checkExtension e.1 e.2) = true)
    (r : UnlistedTest C lo a b) : NoLayer 9 lo 30 q d a b := by
  intro X L
  cases h : layerTest 9 lo 30 a b X L with
  | false => rfl
  | true =>
    by_cases m : Listed C X
    · obtain ⟨e,u,p,c⟩ := m
      exact (no_labels (List.all_eq_true.mp checked e u) (rules_of_layer h c)).elim
    · exact h.symm.trans (r _ (residual_of_layer h) m (needs_of_layer h) L)

/-- Inclusion here is pointwise inclusion of rows, on the same vertex set. -/
def Census34 : Prop :=
  ∀ X : Fin 34 → Finset (Fin 34), Minimal (ResidualGraph 118 130) X → Contains34 X

theorem census_by_witnesses : Census34 ↔
    ∀ X : Fin 34 → Finset (Fin 34), ResidualGraph 118 130 X → Critical X → Contains34 X := by
  constructor
  · exact fun h X r c => h X (minimal_critical.mpr ⟨r,c⟩)
  · exact fun h X m => h X m.1 (minimal_critical.mp m).2

theorem Census34.contains (h : Census34) {X : Fin 34 → Finset (Fin 34)}
    (r : ResidualGraph 118 130 X) : Contains34 X := by
  obtain ⟨Y,s,m⟩ := exists_minimal_le_of_wellFoundedLT (ResidualGraph 118 130) X r
  obtain ⟨p,sub⟩ := h Y m
  exact ⟨p,fun i j e => s (p i) (sub i j e)⟩

theorem Census34.six (h : Census34) : NoLayer 9 6 30 34 6 117 130 := by
  intro X L
  cases ok : layerTest 9 6 30 117 130 X L with
  | false => rfl
  | true =>
    exact ok.symm.trans (reject34 (h.contains (residual_of_layer ok).floor) _)

end Erdos151
