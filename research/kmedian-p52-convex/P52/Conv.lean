import P52.Base

open Finset SimpleGraph

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace P52

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

section med
variable {μ : V} (hc : G.Connected) (hμ : Medico G μ)
include hc hμ

variable (hK : K23free G)
variable {t x1 x2 x3 y12 y13 y23 : V}

omit hc hμ in
lemma IsQ.ne (hQ : IsQ G t x1 x2 x3 y12 y13 y23) :
    x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧ y12 ≠ y13 ∧ y12 ≠ y23 ∧ y13 ≠ y23 ∧
    t ≠ y12 ∧ t ≠ y13 ∧ t ≠ y23 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e
  · exact hQ.n2 (e ▸ hQ.b13)
  · exact hQ.n3 (e ▸ hQ.b12)
  · exact hQ.n3 (e ▸ hQ.b21)
  · exact hQ.n2 (e ▸ hQ.b21)
  · exact hQ.n1 (e ▸ hQ.b12)
  · exact hQ.n1 (e ▸ hQ.b13)
  · exact hQ.n3 (e ▸ hQ.a3.symm)
  · exact hQ.n2 (e ▸ hQ.a2.symm)
  · exact hQ.n1 (e ▸ hQ.a1.symm)

lemma IsQ.swap12 (hQ : IsQ G t x1 x2 x3 y12 y13 y23) : IsQ G t x2 x1 x3 y12 y23 y13 :=
  mkQ hc hμ hQ.a2 hQ.a1 hQ.a3 hQ.b21 hQ.b12 hQ.b23 hQ.b32 hQ.b13 hQ.b31 hQ.n2 hQ.n1 hQ.n3

lemma IsQ.swap13 (hQ : IsQ G t x1 x2 x3 y12 y13 y23) : IsQ G t x3 x2 x1 y23 y13 y12 :=
  mkQ hc hμ hQ.a3 hQ.a2 hQ.a1 hQ.b32 hQ.b23 hQ.b31 hQ.b13 hQ.b21 hQ.b12 hQ.n3 hQ.n2 hQ.n1

lemma IsQ.swap23 (hQ : IsQ G t x1 x2 x3 y12 y13 y23) : IsQ G t x1 x3 x2 y13 y12 y23 :=
  mkQ hc hμ hQ.a1 hQ.a3 hQ.a2 hQ.b13 hQ.b31 hQ.b12 hQ.b21 hQ.b32 hQ.b23 hQ.n1 hQ.n3 hQ.n2

omit hc hμ in
lemma inQ12 {w : V} : InQ t x2 x1 x3 y12 y23 y13 w ↔ InQ t x1 x2 x3 y12 y13 y23 w := by
  unfold InQ; constructor <;> intro h <;> rcases h with h | h | h | h | h | h | h <;>
    simp only [h, eq_self_iff_true, true_or, or_true]
omit hc hμ in
lemma inQ13 {w : V} : InQ t x3 x2 x1 y23 y13 y12 w ↔ InQ t x1 x2 x3 y12 y13 y23 w := by
  unfold InQ; constructor <;> intro h <;> rcases h with h | h | h | h | h | h | h <;>
    simp only [h, eq_self_iff_true, true_or, or_true]
omit hc hμ in
lemma inQ23 {w : V} : InQ t x1 x3 x2 y13 y12 y23 w ↔ InQ t x1 x2 x3 y12 y13 y23 w := by
  unfold InQ; constructor <;> intro h <;> rcases h with h | h | h | h | h | h | h <;>
    simp only [h, eq_self_iff_true, true_or, or_true]

omit hc hμ in
lemma POK_mono {P P' : V → Prop} {a b : V} (h : ∀ w, P w → P' w) (hp : POK G P a b) :
    POK G P' a b := fun w hw => h w (hp w hw)

include hK in
/-- Convexity of an induced `Q3^-` from the six non-trivial interval facts. -/
lemma conv_of_facts (hQ : IsQ G t x1 x2 x3 y12 y13 y23)
    (yA : ∀ w, G.Adj y12 w → G.Adj y13 w → w = x1)
    (yB : ∀ w, G.Adj y12 w → G.Adj y23 w → w = x2)
    (yC : ∀ w, G.Adj y13 w → G.Adj y23 w → w = x3)
    (gA : ∀ a b, G.Adj x1 a → G.Adj a b → G.Adj b y23 →
      InQ t x1 x2 x3 y12 y13 y23 a ∧ InQ t x1 x2 x3 y12 y13 y23 b)
    (gB : ∀ a b, G.Adj x2 a → G.Adj a b → G.Adj b y13 →
      InQ t x1 x2 x3 y12 y13 y23 a ∧ InQ t x1 x2 x3 y12 y13 y23 b)
    (gC : ∀ a b, G.Adj x3 a → G.Adj a b → G.Adj b y12 →
      InQ t x1 x2 x3 y12 y13 y23 a ∧ InQ t x1 x2 x3 y12 y13 y23 b) :
    ∀ a b, InQ t x1 x2 x3 y12 y13 y23 a → InQ t x1 x2 x3 y12 y13 y23 b →
      POK G (InQ t x1 x2 x3 y12 y13 y23) a b := by
  obtain ⟨h12, h13, h23, g1, g2, g3, k1, k2, k3⟩ := hQ.ne
  have p_t : InQ t x1 x2 x3 y12 y13 y23 t := by simp only [InQ, eq_self_iff_true, true_or, or_true]
  have p_x1 : InQ t x1 x2 x3 y12 y13 y23 x1 := by simp only [InQ, eq_self_iff_true, true_or, or_true]
  have p_x2 : InQ t x1 x2 x3 y12 y13 y23 x2 := by simp only [InQ, eq_self_iff_true, true_or, or_true]
  have p_x3 : InQ t x1 x2 x3 y12 y13 y23 x3 := by simp only [InQ, eq_self_iff_true, true_or, or_true]
  have p_y12 : InQ t x1 x2 x3 y12 y13 y23 y12 := by simp only [InQ, eq_self_iff_true, true_or, or_true]
  have p_y13 : InQ t x1 x2 x3 y12 y13 y23 y13 := by simp only [InQ, eq_self_iff_true, true_or, or_true]
  have p_y23 : InQ t x1 x2 x3 y12 y13 y23 y23 := by simp only [InQ, eq_self_iff_true, true_or, or_true]
  have l1 := layer_adj hc hμ hQ.a1
  have l2 := layer_adj hc hμ hQ.a2
  have l3 := layer_adj hc hμ hQ.a3
  have l4 := layer_adj hc hμ hQ.b12
  have l5 := layer_adj hc hμ hQ.b21
  have l6 := layer_adj hc hμ hQ.b13
  have l7 := layer_adj hc hμ hQ.b31
  have l8 := layer_adj hc hμ hQ.b23
  have l9 := layer_adj hc hμ hQ.b32
  have f_t_y12 : POK G (InQ t x1 x2 x3 y12 y13 y23) t y12 :=
    POK_two hc (d2of hc hμ k1 (dle2 hc hQ.a1 hQ.b12) (by omega)) p_t p_y12 (fun w h1 h2 => by
      rcases cn hc hμ hK k1 h12 hQ.a1 hQ.a2 hQ.b12.symm hQ.b21.symm h1 h2.symm with e | e <;>
        rw [e] <;> assumption)
  have f_t_y13 : POK G (InQ t x1 x2 x3 y12 y13 y23) t y13 :=
    POK_two hc (d2of hc hμ k2 (dle2 hc hQ.a1 hQ.b13) (by omega)) p_t p_y13 (fun w h1 h2 => by
      rcases cn hc hμ hK k2 h13 hQ.a1 hQ.a3 hQ.b13.symm hQ.b31.symm h1 h2.symm with e | e <;>
        rw [e] <;> assumption)
  have f_t_y23 : POK G (InQ t x1 x2 x3 y12 y13 y23) t y23 :=
    POK_two hc (d2of hc hμ k3 (dle2 hc hQ.a2 hQ.b23) (by omega)) p_t p_y23 (fun w h1 h2 => by
      rcases cn hc hμ hK k3 h23 hQ.a2 hQ.a3 hQ.b23.symm hQ.b32.symm h1 h2.symm with e | e <;>
        rw [e] <;> assumption)
  have f_x1_x2 : POK G (InQ t x1 x2 x3 y12 y13 y23) x1 x2 :=
    POK_two hc (d2of hc hμ h12 (dle2 hc hQ.a1.symm hQ.a2) (by omega)) p_x1 p_x2 (fun w h1 h2 => by
      rcases cn hc hμ hK h12 k1 hQ.a1.symm hQ.b12 hQ.a2.symm hQ.b21 h1 h2.symm with e | e <;>
        rw [e] <;> assumption)
  have f_x1_x3 : POK G (InQ t x1 x2 x3 y12 y13 y23) x1 x3 :=
    POK_two hc (d2of hc hμ h13 (dle2 hc hQ.a1.symm hQ.a3) (by omega)) p_x1 p_x3 (fun w h1 h2 => by
      rcases cn hc hμ hK h13 k2 hQ.a1.symm hQ.b13 hQ.a3.symm hQ.b31 h1 h2.symm with e | e <;>
        rw [e] <;> assumption)
  have f_x2_x3 : POK G (InQ t x1 x2 x3 y12 y13 y23) x2 x3 :=
    POK_two hc (d2of hc hμ h23 (dle2 hc hQ.a2.symm hQ.a3) (by omega)) p_x2 p_x3 (fun w h1 h2 => by
      rcases cn hc hμ hK h23 k3 hQ.a2.symm hQ.b23 hQ.a3.symm hQ.b32 h1 h2.symm with e | e <;>
        rw [e] <;> assumption)
  have f_y12_y13 : POK G (InQ t x1 x2 x3 y12 y13 y23) y12 y13 :=
    POK_two hc (d2of hc hμ g1 (dle2 hc hQ.b12.symm hQ.b13) (by omega)) p_y12 p_y13
      (fun w h1 h2 => by rw [yA w h1 h2.symm]; exact p_x1)
  have f_y12_y23 : POK G (InQ t x1 x2 x3 y12 y13 y23) y12 y23 :=
    POK_two hc (d2of hc hμ g2 (dle2 hc hQ.b21.symm hQ.b23) (by omega)) p_y12 p_y23
      (fun w h1 h2 => by rw [yB w h1 h2.symm]; exact p_x2)
  have f_y13_y23 : POK G (InQ t x1 x2 x3 y12 y13 y23) y13 y23 :=
    POK_two hc (d2of hc hμ g3 (dle2 hc hQ.b31.symm hQ.b32) (by omega)) p_y13 p_y23
      (fun w h1 h2 => by rw [yC w h1 h2.symm]; exact p_x3)
  have f_x1_y23 : POK G (InQ t x1 x2 x3 y12 y13 y23) x1 y23 :=
    POK_three hc (d3of hc hμ (ne_of_layer hc hμ (by omega)) hQ.n1
      (dle3 hc hQ.a1.symm hQ.a2 hQ.b23) (by omega)) p_x1 p_y23 gA
  have f_x2_y13 : POK G (InQ t x1 x2 x3 y12 y13 y23) x2 y13 :=
    POK_three hc (d3of hc hμ (ne_of_layer hc hμ (by omega)) hQ.n2
      (dle3 hc hQ.a2.symm hQ.a1 hQ.b13) (by omega)) p_x2 p_y13 gB
  have f_x3_y12 : POK G (InQ t x1 x2 x3 y12 y13 y23) x3 y12 :=
    POK_three hc (d3of hc hμ (ne_of_layer hc hμ (by omega)) hQ.n3
      (dle3 hc hQ.a3.symm hQ.a1 hQ.b12) (by omega)) p_x3 p_y12 gC
  intro a b ha hb
  unfold InQ at ha hb
  rcases ha with ha | ha | ha | ha | ha | ha | ha <;> subst ha
  · rcases hb with hb | hb | hb | hb | hb | hb | hb <;> subst hb
    · exact POK_self hc p_t
    · exact POK_adj hc hQ.a1 p_t p_x1
    · exact POK_adj hc hQ.a2 p_t p_x2
    · exact POK_adj hc hQ.a3 p_t p_x3
    · exact f_t_y12
    · exact f_t_y13
    · exact f_t_y23
  · rcases hb with hb | hb | hb | hb | hb | hb | hb <;> subst hb
    · exact (POK_adj hc hQ.a1 p_t p_x1).symm
    · exact POK_self hc p_x1
    · exact f_x1_x2
    · exact f_x1_x3
    · exact POK_adj hc hQ.b12 p_x1 p_y12
    · exact POK_adj hc hQ.b13 p_x1 p_y13
    · exact f_x1_y23
  · rcases hb with hb | hb | hb | hb | hb | hb | hb <;> subst hb
    · exact (POK_adj hc hQ.a2 p_t p_x2).symm
    · exact f_x1_x2.symm
    · exact POK_self hc p_x2
    · exact f_x2_x3
    · exact POK_adj hc hQ.b21 p_x2 p_y12
    · exact f_x2_y13
    · exact POK_adj hc hQ.b23 p_x2 p_y23
  · rcases hb with hb | hb | hb | hb | hb | hb | hb <;> subst hb
    · exact (POK_adj hc hQ.a3 p_t p_x3).symm
    · exact f_x1_x3.symm
    · exact f_x2_x3.symm
    · exact POK_self hc p_x3
    · exact f_x3_y12
    · exact POK_adj hc hQ.b31 p_x3 p_y13
    · exact POK_adj hc hQ.b32 p_x3 p_y23
  · rcases hb with hb | hb | hb | hb | hb | hb | hb <;> subst hb
    · exact f_t_y12.symm
    · exact (POK_adj hc hQ.b12 p_x1 p_y12).symm
    · exact (POK_adj hc hQ.b21 p_x2 p_y12).symm
    · exact f_x3_y12.symm
    · exact POK_self hc p_y12
    · exact f_y12_y13
    · exact f_y12_y23
  · rcases hb with hb | hb | hb | hb | hb | hb | hb <;> subst hb
    · exact f_t_y13.symm
    · exact (POK_adj hc hQ.b13 p_x1 p_y13).symm
    · exact f_x2_y13.symm
    · exact (POK_adj hc hQ.b31 p_x3 p_y13).symm
    · exact f_y12_y13.symm
    · exact POK_self hc p_y13
    · exact f_y13_y23
  · rcases hb with hb | hb | hb | hb | hb | hb | hb <;> subst hb
    · exact f_t_y23.symm
    · exact f_x1_y23.symm
    · exact (POK_adj hc hQ.b23 p_x2 p_y23).symm
    · exact (POK_adj hc hQ.b32 p_x3 p_y23).symm
    · exact f_y12_y23.symm
    · exact f_y13_y23.symm
    · exact POK_self hc p_y23

end med
end P52
