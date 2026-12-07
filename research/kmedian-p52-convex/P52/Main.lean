import P52.L1
import P52.LM

/-!
# Problem 5.2 of Yan–Xie–Huang–Xu (arXiv:2612.06800)

Every finite connected graph with a medico vertex that is not median and has no (induced) `K_{2,4}`
contains a convex `K_{2,3}` or a convex induced `Q3^-`.
-/

open Finset SimpleGraph

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace P52

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Median graph: every triple has exactly one median. -/
def IsMedian (G : SimpleGraph V) : Prop :=
  ∀ u v w : V, (I G u v ∩ I G v w ∩ I G u w).card = 1

/-- Convex vertex set. -/
def Convex (G : SimpleGraph V) (S : Finset V) : Prop := ∀ a ∈ S, ∀ b ∈ S, I G a b ⊆ S

/-- No induced `K_{2,4}`. -/
def K24free (G : SimpleGraph V) : Prop :=
  ∀ a b c1 c2 c3 c4 : V, a ≠ b → c1 ≠ c2 → c1 ≠ c3 → c1 ≠ c4 → c2 ≠ c3 → c2 ≠ c4 → c3 ≠ c4 →
    G.Adj a c1 → G.Adj a c2 → G.Adj a c3 → G.Adj a c4 →
    G.Adj b c1 → G.Adj b c2 → G.Adj b c3 → G.Adj b c4 →
    ¬ G.Adj a b → ¬ G.Adj c1 c2 → ¬ G.Adj c1 c3 → ¬ G.Adj c1 c4 → ¬ G.Adj c2 c3 →
    ¬ G.Adj c2 c4 → ¬ G.Adj c3 c4 → False

/-- Induced `K_{2,3}` with sides `{a,b}` and `{c1,c2,c3}`. -/
structure IsK23 (G : SimpleGraph V) (a b c1 c2 c3 : V) : Prop where
  ab : a ≠ b
  c12 : c1 ≠ c2
  c13 : c1 ≠ c3
  c23 : c2 ≠ c3
  a1 : G.Adj a c1
  a2 : G.Adj a c2
  a3 : G.Adj a c3
  b1 : G.Adj b c1
  b2 : G.Adj b c2
  b3 : G.Adj b c3
  nab : ¬ G.Adj a b
  n12 : ¬ G.Adj c1 c2
  n13 : ¬ G.Adj c1 c3
  n23 : ¬ G.Adj c2 c3

def InK (a b c1 c2 c3 w : V) : Prop := w = a ∨ w = b ∨ w = c1 ∨ w = c2 ∨ w = c3

section main
variable {μ : V} (hc : G.Connected) (hμ : Medico G μ)
include hc hμ

lemma isMedian (hK : K23free G) (hcube : Cube G) : IsMedian G := by
  have hQ := QC_all hc hμ hcube
  intro u v w
  obtain ⟨m, m1, m2, m3⟩ := medEx hc hμ hQ _ u v w rfl
  refine Finset.card_eq_one.mpr ⟨m, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · simp only [mem_inter, mem_I]; exact ⟨⟨m1, m2⟩, m3⟩
  · intro m' hm'
    simp only [mem_inter, mem_I] at hm'
    exact medUn hc hμ hQ hK _ u v w m' m rfl ⟨hm'.1.1, hm'.1.2, hm'.2⟩ ⟨m1, m2, m3⟩

/-- Lemma A, oriented case. -/
lemma convK23o (hK24 : K24free G) {a b c1 c2 c3 : V} (K : IsK23 G a b c1 c2 c3)
    (hl : G.dist μ a + 2 = G.dist μ b) :
    ∀ p q, InK a b c1 c2 c3 p → InK a b c1 c2 c3 q → POK G (InK a b c1 c2 c3) p q := by
  have p_a : InK a b c1 c2 c3 a := by simp only [InK, eq_self_iff_true, true_or, or_true]
  have p_b : InK a b c1 c2 c3 b := by simp only [InK, eq_self_iff_true, true_or, or_true]
  have p_c1 : InK a b c1 c2 c3 c1 := by simp only [InK, eq_self_iff_true, true_or, or_true]
  have p_c2 : InK a b c1 c2 c3 c2 := by simp only [InK, eq_self_iff_true, true_or, or_true]
  have p_c3 : InK a b c1 c2 c3 c3 := by simp only [InK, eq_self_iff_true, true_or, or_true]
  have cc : ∀ ci cj, ci ≠ cj → G.Adj a ci → G.Adj a cj → G.Adj b ci → G.Adj b cj →
      InK a b c1 c2 c3 ci → InK a b c1 c2 c3 cj → POK G (InK a b c1 c2 c3) ci cj := by
    intro ci cj hij hai haj hbi hbj pi pj
    have li := layer_adj hc hμ hai; have lj := layer_adj hc hμ haj
    have li' := layer_adj hc hμ hbi; have lj' := layer_adj hc hμ hbj
    refine POK_two hc (d2of hc hμ hij (dle2 hc hai.symm haj) (by omega)) pi pj (fun w h1 h2 => ?_)
    rcases layer_adj hc hμ h1 with e | e
    · rw [upUn hc hμ hij (by omega) h1 h2.symm e hbi.symm hbj.symm (by omega)]; exact p_b
    · rw [downUn hc hμ hij (by omega) h1.symm h2 e hai haj (by omega)]; exact p_a
  have f_c1_c2 := cc c1 c2 K.c12 K.a1 K.a2 K.b1 K.b2 p_c1 p_c2
  have f_c1_c3 := cc c1 c3 K.c13 K.a1 K.a3 K.b1 K.b3 p_c1 p_c3
  have f_c2_c3 := cc c2 c3 K.c23 K.a2 K.a3 K.b2 K.b3 p_c2 p_c3
  have l1 := layer_adj hc hμ K.a1; have m1 := layer_adj hc hμ K.b1
  have f_a_b : POK G (InK a b c1 c2 c3) a b :=
    POK_two hc (d2of hc hμ K.ab (dle2 hc K.a1 K.b1.symm) (by omega)) p_a p_b (fun w h1 h2 => by
      by_contra hw
      unfold InK at hw
      push Not at hw
      exact hK24 a b c1 c2 c3 w K.ab K.c12 K.c13 (Ne.symm hw.2.2.1) K.c23 (Ne.symm hw.2.2.2.1)
        (Ne.symm hw.2.2.2.2) K.a1 K.a2 K.a3 h1 K.b1 K.b2 K.b3 h2.symm K.nab K.n12 K.n13
        (noTri hc hμ K.a1.symm h1) K.n23 (noTri hc hμ K.a2.symm h1) (noTri hc hμ K.a3.symm h1))
  intro p q hp hq
  unfold InK at hp hq
  rcases hp with hp | hp | hp | hp | hp <;> subst hp
  · rcases hq with hq | hq | hq | hq | hq <;> subst hq
    · exact POK_self hc p_a
    · exact f_a_b
    · exact POK_adj hc K.a1 p_a p_c1
    · exact POK_adj hc K.a2 p_a p_c2
    · exact POK_adj hc K.a3 p_a p_c3
  · rcases hq with hq | hq | hq | hq | hq <;> subst hq
    · exact f_a_b.symm
    · exact POK_self hc p_b
    · exact POK_adj hc K.b1 p_b p_c1
    · exact POK_adj hc K.b2 p_b p_c2
    · exact POK_adj hc K.b3 p_b p_c3
  · rcases hq with hq | hq | hq | hq | hq <;> subst hq
    · exact (POK_adj hc K.a1 p_a p_c1).symm
    · exact (POK_adj hc K.b1 p_b p_c1).symm
    · exact POK_self hc p_c1
    · exact f_c1_c2
    · exact f_c1_c3
  · rcases hq with hq | hq | hq | hq | hq <;> subst hq
    · exact (POK_adj hc K.a2 p_a p_c2).symm
    · exact (POK_adj hc K.b2 p_b p_c2).symm
    · exact f_c1_c2.symm
    · exact POK_self hc p_c2
    · exact f_c2_c3
  · rcases hq with hq | hq | hq | hq | hq <;> subst hq
    · exact (POK_adj hc K.a3 p_a p_c3).symm
    · exact (POK_adj hc K.b3 p_b p_c3).symm
    · exact f_c1_c3.symm
    · exact f_c2_c3.symm
    · exact POK_self hc p_c3

lemma kLay {a b c1 c2 c3 : V} (K : IsK23 G a b c1 c2 c3) :
    G.dist μ a + 2 = G.dist μ b ∨ G.dist μ b + 2 = G.dist μ a := by
  have l1 := layer_adj hc hμ K.a1; have l2 := layer_adj hc hμ K.a2; have l3 := layer_adj hc hμ K.a3
  have m1 := layer_adj hc hμ K.b1
  rcases (by omega : G.dist μ a = G.dist μ b ∨ G.dist μ a + 2 = G.dist μ b ∨
    G.dist μ b + 2 = G.dist μ a) with h | h | h
  · exfalso
    have up : ∀ ci cj, ci ≠ cj → G.Adj a ci → G.Adj b ci → G.Adj a cj → G.Adj b cj →
        G.dist μ a + 1 = G.dist μ ci → G.dist μ a + 1 = G.dist μ cj → False :=
      fun ci cj hij hai hbi haj hbj e1 e2 => hij (upUn hc hμ K.ab h hai hbi e1 haj hbj e2)
    have dn : ∀ ci cj, ci ≠ cj → G.Adj a ci → G.Adj b ci → G.Adj a cj → G.Adj b cj →
        G.dist μ ci + 1 = G.dist μ a → G.dist μ cj + 1 = G.dist μ a → False :=
      fun ci cj hij hai hbi haj hbj e1 e2 =>
        hij (downUn hc hμ K.ab h hai.symm hbi.symm e1 haj.symm hbj.symm e2)
    rcases l1 with e1 | e1 <;> rcases l2 with e2 | e2 <;> rcases l3 with e3 | e3
    all_goals first
      | exact up c1 c2 K.c12 K.a1 K.b1 K.a2 K.b2 e1 e2
      | exact up c1 c3 K.c13 K.a1 K.b1 K.a3 K.b3 e1 e3
      | exact up c2 c3 K.c23 K.a2 K.b2 K.a3 K.b3 e2 e3
      | exact dn c1 c2 K.c12 K.a1 K.b1 K.a2 K.b2 e1 e2
      | exact dn c1 c3 K.c13 K.a1 K.b1 K.a3 K.b3 e1 e3
      | exact dn c2 c3 K.c23 K.a2 K.b2 K.a3 K.b3 e2 e3
  · exact Or.inl h
  · exact Or.inr h

omit hc hμ in
lemma IsK23.swap {a b c1 c2 c3 : V} (K : IsK23 G a b c1 c2 c3) : IsK23 G b a c1 c2 c3 :=
  ⟨K.ab.symm, K.c12, K.c13, K.c23, K.b1, K.b2, K.b3, K.a1, K.a2, K.a3,
    fun h => K.nab h.symm, K.n12, K.n13, K.n23⟩

/-- **Lemma A.** In a `K_{2,4}`-free graph with a medico vertex every induced `K_{2,3}` is convex. -/
lemma convK23 (hK24 : K24free G) {a b c1 c2 c3 : V} (K : IsK23 G a b c1 c2 c3) :
    Convex G {a, b, c1, c2, c3} := by
  have key : ∀ p q, InK a b c1 c2 c3 p → InK a b c1 c2 c3 q → POK G (InK a b c1 c2 c3) p q := by
    rcases kLay hc hμ K with h | h
    · exact convK23o hc hμ hK24 K h
    · have hs : ∀ w, InK b a c1 c2 c3 w ↔ InK a b c1 c2 c3 w := fun w => by
        unfold InK; exact or_left_comm
      intro p q hp hq
      exact POK_mono (fun w hw => (hs w).mp hw)
        (convK23o hc hμ hK24 K.swap h p q ((hs p).mpr hp) ((hs q).mpr hq))
  intro p hp q hq w hw
  have hp' : InK a b c1 c2 c3 p := by simpa [InK] using hp
  have hq' : InK a b c1 c2 c3 q := by simpa [InK] using hq
  have := key p q hp' hq' w (mem_I.mp hw)
  unfold InK at this
  simp only [mem_insert, mem_singleton]
  exact this

/-- **Main theorem (Problem 5.2, affirmative).** -/
theorem main (hnm : ¬ IsMedian G) (hK24 : K24free G) :
    (∃ t x1 x2 x3 y12 y13 y23 : V, IsQ G t x1 x2 x3 y12 y13 y23 ∧
        Convex G {t, x1, x2, x3, y12, y13, y23}) ∨
      (∃ a b c1 c2 c3 : V, IsK23 G a b c1 c2 c3 ∧ Convex G {a, b, c1, c2, c3}) := by
  by_cases hex : ∃ a b c1 c2 c3 : V, a ≠ b ∧ c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3 ∧ G.Adj a c1 ∧
      G.Adj a c2 ∧ G.Adj a c3 ∧ G.Adj b c1 ∧ G.Adj b c2 ∧ G.Adj b c3
  · right
    obtain ⟨a, b, c1, c2, c3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hex
    have K : IsK23 G a b c1 c2 c3 := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      noTri hc hμ h5 h8.symm, noTri hc hμ h5.symm h6, noTri hc hμ h5.symm h7,
      noTri hc hμ h6.symm h7⟩
    exact ⟨a, b, c1, c2, c3, K, convK23 hc hμ hK24 K⟩
  · left
    have hK : K23free G := fun a b c1 c2 c3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      hex ⟨a, b, c1, c2, c3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    by_contra hno
    apply hnm
    apply isMedian hc hμ hK
    intro t x1 x2 x3 y12 y13 y23 hQ
    by_contra hnc
    apply hno
    refine ⟨t, x1, x2, x3, y12, y13, y23, hQ, ?_⟩
    have hinc : ∀ z, G.Adj z y12 → G.Adj z y13 → G.Adj z y23 → False :=
      fun z h1 h2 h3 => hnc ⟨z, h1, h2, h3⟩
    intro p hp q hq w hw
    have hp' : InQ t x1 x2 x3 y12 y13 y23 p := by simpa [InQ] using hp
    have hq' : InQ t x1 x2 x3 y12 y13 y23 q := by simpa [InQ] using hq
    have := L1 hc hμ hK hQ hinc p q hp' hq' w (mem_I.mp hw)
    unfold InQ at this
    simp only [mem_insert, mem_singleton]
    exact this

end main

/-- Statement in the paper's terms: `G` is a (finite, connected) `k`-median graph, i.e. has a
medico vertex. -/
theorem problem_5_2 (hc : G.Connected) (hk : ∃ μ, Medico G μ) (hnm : ¬ IsMedian G)
    (hK24 : K24free G) :
    (∃ t x1 x2 x3 y12 y13 y23 : V, IsQ G t x1 x2 x3 y12 y13 y23 ∧
        Convex G {t, x1, x2, x3, y12, y13, y23}) ∨
      (∃ a b c1 c2 c3 : V, IsK23 G a b c1 c2 c3 ∧ Convex G {a, b, c1, c2, c3}) := by
  obtain ⟨μ, hμ⟩ := hk
  exact main hc hμ hnm hK24

end P52

#print axioms P52.problem_5_2
