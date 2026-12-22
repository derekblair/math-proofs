import P52.Main

/-!
# Finite form of Problem 5.2

The finite statement uses `Finset` intervals and `card = 1`, exactly as in the original
(finite-only) formalisation; it is derived from the general theorem `P52.problem_5_2`.
-/

open Finset SimpleGraph

namespace P52.Fin

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

noncomputable def IF (G : SimpleGraph V) (a b : V) : Finset V :=
  univ.filter (fun w => G.dist a w + G.dist w b = G.dist a b)

def MedicoF (G : SimpleGraph V) (μ : V) : Prop :=
  ∀ u v, u ≠ μ → v ≠ μ → u ≠ v → (IF G μ u ∩ IF G μ v ∩ IF G u v).card = 1

def IsMedianF (G : SimpleGraph V) : Prop :=
  ∀ u v w : V, (IF G u v ∩ IF G v w ∩ IF G u w).card = 1

def ConvexF (G : SimpleGraph V) (S : Finset V) : Prop := ∀ a ∈ S, ∀ b ∈ S, IF G a b ⊆ S

lemma card_one_iff (a b c d e f : V) :
    (IF G a b ∩ IF G c d ∩ IF G e f).card = 1 ↔ ∃! m, m ∈ I G a b ∩ I G c d ∩ I G e f := by
  have hm : ∀ m, m ∈ IF G a b ∩ IF G c d ∩ IF G e f ↔ m ∈ I G a b ∩ I G c d ∩ I G e f := by
    intro m; simp [IF, I, and_assoc]
  constructor
  · intro h
    obtain ⟨m, hs⟩ := card_eq_one.mp h
    refine ⟨m, (hm m).mp (by rw [hs]; exact mem_singleton_self m), fun y hy => ?_⟩
    have := (hm y).mpr hy
    rw [hs] at this
    exact mem_singleton.mp this
  · rintro ⟨m, h1, h2⟩
    refine card_eq_one.mpr ⟨m, eq_singleton_iff_unique_mem.mpr ⟨(hm m).mpr h1, fun y hy => ?_⟩⟩
    exact h2 y ((hm y).mp hy)

theorem problem_5_2_fin (hc : G.Connected) (hk : ∃ μ, MedicoF G μ) (hnm : ¬ IsMedianF G)
    (hK24 : K24free G) :
    (∃ t x1 x2 x3 y12 y13 y23 : V, IsQ G t x1 x2 x3 y12 y13 y23 ∧
        ConvexF G {t, x1, x2, x3, y12, y13, y23}) ∨
      (∃ a b c1 c2 c3 : V, IsK23 G a b c1 c2 c3 ∧ ConvexF G {a, b, c1, c2, c3}) := by
  obtain ⟨μ, hμ⟩ := hk
  have hμ' : Medico G μ := fun u v hu hv huv => (card_one_iff _ _ _ _ _ _).mp (hμ u v hu hv huv)
  have hnm' : ¬ IsMedian G := fun h => hnm (fun u v w => (card_one_iff _ _ _ _ _ _).mpr (h u v w))
  rcases problem_5_2 hc ⟨μ, hμ'⟩ hnm' hK24 with ⟨t, x1, x2, x3, y12, y13, y23, hQ, hC⟩ |
      ⟨a, b, c1, c2, c3, hK, hC⟩
  · left
    refine ⟨t, x1, x2, x3, y12, y13, y23, hQ, fun p hp q hq w hw => ?_⟩
    have := hC p (by simpa using hp) q (by simpa using hq) (by simpa [IF, I] using hw)
    simpa using this
  · right
    refine ⟨a, b, c1, c2, c3, hK, fun p hp q hq w hw => ?_⟩
    have := hC p (by simpa using hp) q (by simpa using hq) (by simpa [IF, I] using hw)
    simpa using this

end P52.Fin

#print axioms P52.Fin.problem_5_2_fin
