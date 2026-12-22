import MathProofs.C6Sharp.Witness

/-! The extremal statement directly on finite subsets of the ambient
edge set. The intermediary spanning graph has exactly the chosen edges. -/

namespace C6Sharp
open SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Each pair shares an endpoint or has a cross edge in the ambient graph. -/
def Strong (G : SimpleGraph V) (F : Finset (Sym2 V)) : Prop :=
  ∀ ⦃a b c d : V⦄, s(a,b) ∈ F → s(c,d) ∈ F →
    a = c ∨ a = d ∨ b = c ∨ b = d ∨ G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d

theorem upper {Δ : ℕ} (lo : 5 ≤ Δ) (cap : ∀ v, G.degree v ≤ Δ)
    (free : ¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6)
    {F : Finset (Sym2 V)} (sub : F ⊆ G.edgeFinset) (strong : Strong G F) :
    F.card ≤ 5*Δ - 10 := by
  classical
  have edge {a b : V} (h : s(a,b) ∈ F) : G.Adj a b := mem_edgeFinset.mp (sub h)
  suffices ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      (∀ a b, H.Adj a b ↔ s(a,b) ∈ F) → F.card ≤ 5*Δ - 10 by
    apply this (fromEdgeSet (F : Set (Sym2 V)))
    intro a b
    exact ⟨fun h => h.1,fun h => ⟨h,(edge h).ne⟩⟩
  intro H _ chosen
  have le : H ≤ G := fun _ _ h => edge ((chosen _ _).mp h)
  have pair : C6Skeleton.StrongEdges G H :=
    fun _ _ _ _ h k => strong ((chosen _ _).mp h) ((chosen _ _).mp k)
  have exactEdges : H.edgeFinset = F := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b => rw [mem_edgeFinset]; exact chosen a b
  rw [← exactEdges]
  exact C6Skeleton.strong_clique_c6_upper G H le pair free Δ cap lo

/-- Sizes attained on finite simple hosts of maximum degree at most Δ. -/
def sizes (Δ : ℕ) : Set ℕ := {m |
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (B : SimpleGraph W)
    (_ : DecidableRel B.Adj) (F : Finset (Sym2 W)),
    (∀ v, B.degree v ≤ Δ) ∧
    (¬ ∃ x, ∃ p : B.Walk x x, p.IsCycle ∧ p.length = 6) ∧
    F ⊆ B.edgeFinset ∧ Strong B F ∧ F.card = m}

/-- The sharp C₆-free strong-clique bound, including attainment at every cap. -/
theorem sharp (Δ : ℕ) (lo : 5 ≤ Δ) : IsGreatest (sizes Δ) (5*Δ - 10) := by
  constructor
  · let G := C6HairyFiveWitness.graph (Δ-4)
    obtain ⟨cap,free,pair,sz⟩ := C6Skeleton.strong_clique_c6_attains Δ lo
    refine ⟨C6HairyFiveWitness.V (Δ-4),inferInstance,inferInstance,G,inferInstance,
      G.edgeFinset,cap,free,Finset.Subset.refl _,?_,sz⟩
    intro a b c d e f
    exact pair (mem_edgeFinset.mp e) (mem_edgeFinset.mp f)
  · rintro m ⟨W,f,d,B,g,F,cap,free,sub,pair,rfl⟩
    exact upper lo cap free sub pair

end C6Sharp
