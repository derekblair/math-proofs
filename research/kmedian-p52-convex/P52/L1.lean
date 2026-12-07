import P52.Conv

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

/-! #### Type A: all `xi` one layer above `t`. -/
lemma tA_yy (hQ : IsQ G t x1 x2 x3 y12 y13 y23)
    (hinc : ∀ z, G.Adj z y12 → G.Adj z y13 → G.Adj z y23 → False) (m : ℕ)
    (hx1 : G.dist μ x1 = m + 1) (hx2 : G.dist μ x2 = m + 1) (hx3 : G.dist μ x3 = m + 1)
    (hy12 : G.dist μ y12 = m + 2) (hy13 : G.dist μ y13 = m + 2) (hy23 : G.dist μ y23 = m + 2) :
    ∀ w, G.Adj y12 w → G.Adj y13 w → w = x1 := by
  obtain ⟨h12, h13, h23, g1, g2, g3, k1, k2, k3⟩ := hQ.ne
  intro w h1 h2
  rcases layer_adj hc hμ h1 with e | e
  · exfalso
    have hn : ¬ G.Adj w y23 := fun h3 => hinc w h1.symm h2.symm h3
    have hd : G.dist w y23 = 3 := d3of hc hμ (ne_of_layer hc hμ (by omega)) hn
      (dle3 hc h1.symm hQ.b21.symm hQ.b23) (by omega)
    have q2 := qual hc hμ (u := w) (v := y23) (m := x2) 2 1 hd (by omega) (by omega)
      (dle2 hc hQ.b21 h1) (d1 hQ.b23).le
    have q3 := qual hc hμ (u := w) (v := y23) (m := x3) 2 1 hd (by omega) (by omega)
      (dle2 hc hQ.b31 h2) (d1 hQ.b32).le
    exact h23 (meetUn hc hμ q2 q3)
  · exact downUn hc hμ g1 (by omega) h1.symm h2.symm (by omega) hQ.b12 hQ.b13 (by omega)

include hK in
lemma tA_geo (hQ : IsQ G t x1 x2 x3 y12 y13 y23) (m : ℕ) (ht : G.dist μ t = m)
    (hx1 : G.dist μ x1 = m + 1) (hx2 : G.dist μ x2 = m + 1) (hx3 : G.dist μ x3 = m + 1)
    (hy12 : G.dist μ y12 = m + 2) (hy13 : G.dist μ y13 = m + 2) (hy23 : G.dist μ y23 = m + 2)
    (yB : ∀ w, G.Adj y12 w → G.Adj y23 w → w = x2) :
    ∀ a b, G.Adj x1 a → G.Adj a b → G.Adj b y23 →
      InQ t x1 x2 x3 y12 y13 y23 a ∧ InQ t x1 x2 x3 y12 y13 y23 b := by
  obtain ⟨h12, h13, h23, g1, g2, g3, k1, k2, k3⟩ := hQ.ne
  have hd : G.dist x1 y23 = 3 := d3of hc hμ (ne_of_layer hc hμ (by omega)) hQ.n1
    (dle3 hc hQ.a1.symm hQ.a2 hQ.b23) (by omega)
  have qt := qual hc hμ (u := x1) (v := y23) (m := t) 1 2 hd (by omega) (by omega)
    (d1 hQ.a1).le (dle2 hc hQ.a2 hQ.b23)
  -- b ∈ {x2, x3} when b is one layer above t and t ~ b
  have tb : ∀ b, G.Adj t b → G.Adj b y23 → b = x2 ∨ b = x3 := fun b h h' =>
    cn hc hμ hK k3 h23 hQ.a2 hQ.a3 hQ.b23.symm hQ.b32.symm h h'.symm
  intro a b h1 h2 h3
  rcases layer_adj hc hμ h1 with e | e
  · rcases layer_adj hc hμ h2 with f | f
    · exfalso
      have hnb : ¬ G.Adj b y12 := fun h => by
        have := yB b h.symm h3.symm; subst this; omega
      have hd' : G.dist b y12 = 3 := d3of hc hμ (ne_of_layer hc hμ (by omega)) hnb
        (dle3 hc h3 hQ.b23.symm hQ.b21) (by omega)
      have q1 := qual hc hμ (u := b) (v := y12) (m := x1) 2 1 hd' (by omega) (by omega)
        (dle2 hc h1 h2) (d1 hQ.b12).le
      have q2 := qual hc hμ (u := b) (v := y12) (m := x2) 2 1 hd' (by omega) (by omega)
        (dle2 hc hQ.b23 h3.symm) (d1 hQ.b21).le
      exact h12 (meetUn hc hμ q1 q2)
    · have hb : b = x2 ∨ b = x3 := by
        have hbx1 : b ≠ x1 := fun h => hQ.n1 (h ▸ h3)
        obtain ⟨u, hu1, hu2, hu3⟩ := downEx hc hμ hbx1 (by omega) h2.symm h1
        have qu := qual hc hμ (u := x1) (v := y23) (m := u) 1 2 hd (by omega) (by omega)
          (d1 hu2).le (dle2 hc hu1 h3)
        have := meetUn hc hμ qu qt; subst this
        exact tb b hu1 h3
      rcases hb with hb | hb <;> rw [hb] at h2 ⊢
      · have := upUn hc hμ h12 (by omega) h1 h2.symm (by omega) hQ.b12 hQ.b21 (by omega)
        rw [this]; simp only [InQ, eq_self_iff_true, true_or, or_true, and_self]
      · have := upUn hc hμ h13 (by omega) h1 h2.symm (by omega) hQ.b13 hQ.b31 (by omega)
        rw [this]; simp only [InQ, eq_self_iff_true, true_or, or_true, and_self]
  · have hb : G.dist μ b = m + 1 := by
      have := layer_adj hc hμ h2; have := layer_adj hc hμ h3; omega
    have qa := qual hc hμ (u := x1) (v := y23) (m := a) 1 2 hd (by omega) (by omega)
      (d1 h1.symm).le (dle2 hc h2 h3)
    have := meetUn hc hμ qa qt; subst this
    rcases tb b h2 h3 with e | e <;> rw [e] <;> simp only [InQ, eq_self_iff_true, true_or, or_true, and_self]

include hK in
lemma convA (hQ : IsQ G t x1 x2 x3 y12 y13 y23)
    (hinc : ∀ z, G.Adj z y12 → G.Adj z y13 → G.Adj z y23 → False) (m : ℕ) (ht : G.dist μ t = m)
    (hx1 : G.dist μ x1 = m + 1) (hx2 : G.dist μ x2 = m + 1) (hx3 : G.dist μ x3 = m + 1)
    (hy12 : G.dist μ y12 = m + 2) (hy13 : G.dist μ y13 = m + 2) (hy23 : G.dist μ y23 = m + 2) :
    ∀ a b, InQ t x1 x2 x3 y12 y13 y23 a → InQ t x1 x2 x3 y12 y13 y23 b →
      POK G (InQ t x1 x2 x3 y12 y13 y23) a b := by
  have Q12 := hQ.swap12 hc hμ
  have Q13 := hQ.swap13 hc hμ
  have yA := tA_yy hc hμ hQ hinc m hx1 hx2 hx3 hy12 hy13 hy23
  have yB := tA_yy hc hμ Q12 (fun z a b c => hinc z a c b) m hx2 hx1 hx3 hy12 hy23 hy13
  have yC' := tA_yy hc hμ Q13 (fun z a b c => hinc z c b a) m hx3 hx2 hx1 hy23 hy13 hy12
  have yC : ∀ w, G.Adj y13 w → G.Adj y23 w → w = x3 := fun w a b => yC' w b a
  have gA := tA_geo hc hμ hK hQ m ht hx1 hx2 hx3 hy12 hy13 hy23 yB
  have gB' := tA_geo hc hμ hK Q12 m ht hx2 hx1 hx3 hy12 hy23 hy13 yA
  have gC' := tA_geo hc hμ hK Q13 m ht hx3 hx2 hx1 hy23 hy13 hy12 (fun w a b => yB w b a)
  refine conv_of_facts hc hμ hK hQ yA yB yC gA (fun a b h1 h2 h3 => ?_) (fun a b h1 h2 h3 => ?_)
  · have := gB' a b h1 h2 h3; exact ⟨inQ12.mp this.1, inQ12.mp this.2⟩
  · have := gC' a b h1 h2 h3; exact ⟨inQ13.mp this.1, inQ13.mp this.2⟩

/-! #### Type B: `x1` below `t`, `x2, x3` above. Layers: x1 m, t y12 y13 m+1, x2 x3 m+2, y23 m+3. -/
lemma tB_y1 (hQ : IsQ G t x1 x2 x3 y12 y13 y23)
    (hinc : ∀ z, G.Adj z y12 → G.Adj z y13 → G.Adj z y23 → False) (m : ℕ)
    (ht : G.dist μ t = m + 1) (hx1 : G.dist μ x1 = m) (hx2 : G.dist μ x2 = m + 2)
    (hx3 : G.dist μ x3 = m + 2) (hy12 : G.dist μ y12 = m + 1) (hy13 : G.dist μ y13 = m + 1)
    (hy23 : G.dist μ y23 = m + 3) :
    ∀ w, G.Adj y12 w → G.Adj y13 w → w = x1 := by
  obtain ⟨h12, h13, h23, g1, g2, g3, k1, k2, k3⟩ := hQ.ne
  intro w h1 h2
  rcases layer_adj hc hμ h1 with e | e
  · exfalso
    have hn : ¬ G.Adj w y23 := fun h3 => hinc w h1.symm h2.symm h3
    have hd : G.dist w y23 = 3 := d3of hc hμ (ne_of_layer hc hμ (by omega)) hn
      (dle3 hc h1.symm hQ.b21.symm hQ.b23) (by omega)
    have q1 := qual hc hμ (u := w) (v := y23) (m := y12) 1 2 hd (by omega) (by omega)
      (d1 h1).le (dle2 hc hQ.b21.symm hQ.b23)
    have q2 := qual hc hμ (u := w) (v := y23) (m := y13) 1 2 hd (by omega) (by omega)
      (d1 h2).le (dle2 hc hQ.b31.symm hQ.b32)
    exact g1 (meetUn hc hμ q1 q2)
  · exact downUn hc hμ g1 (by omega) h1.symm h2.symm (by omega) hQ.b12 hQ.b13 (by omega)

include hK in
lemma tB_y2 (hQ : IsQ G t x1 x2 x3 y12 y13 y23)
    (hinc : ∀ z, G.Adj z y12 → G.Adj z y13 → G.Adj z y23 → False) (m : ℕ)
    (ht : G.dist μ t = m + 1) (hx1 : G.dist μ x1 = m) (hx2 : G.dist μ x2 = m + 2)
    (hx3 : G.dist μ x3 = m + 2) (hy12 : G.dist μ y12 = m + 1) (hy13 : G.dist μ y13 = m + 1)
    (hy23 : G.dist μ y23 = m + 3) :
    ∀ u, G.Adj y12 u → G.Adj y23 u → u = x2 := by
  obtain ⟨h12, h13, h23, g1, g2, g3, k1, k2, k3⟩ := hQ.ne
  intro u h1 h2
  by_contra hux2
  have hu : G.dist μ u = m + 2 := by
    have := layer_adj hc hμ h1; have := layer_adj hc hμ h2; omega
  have hux3 : u ≠ x3 := fun e => hQ.n3 (e ▸ h1.symm)
  obtain ⟨e, he1, he2, hel⟩ := downEx hc hμ hux3 (by omega) h2.symm hQ.b32
  have htu : ¬ G.Adj t u := fun h => by
    rcases cn hc hμ hK k1 h12 hQ.a1 hQ.a2 hQ.b12.symm hQ.b21.symm h h1 with f | f
    · subst f; omega
    · exact hux2 f
  have hd : G.dist u t = 3 := d3of hc hμ (ne_of_layer hc hμ (by omega)) (fun h => htu h.symm)
    (dle3 hc h1.symm hQ.b12.symm hQ.a1.symm) (by omega)
  have q1 := qual hc hμ (u := u) (v := t) (m := x1) 2 1 hd (by omega) (by omega)
    (dle2 hc hQ.b12 h1) (d1 hQ.a1.symm).le
  have het : e ≠ t := fun h => htu (h ▸ he1)
  obtain ⟨f, hf1, hf2, hfl⟩ := downEx hc hμ het (by omega) he2 hQ.a3
  have q2 := qual hc hμ (u := u) (v := t) (m := f) 2 1 hd (by omega) (by omega)
    (dle2 hc hf1 he1) (d1 hf2).le
  have hf := meetUn hc hμ q2 q1
  subst hf
  rcases cn hc hμ hK h13 k2 hQ.a1.symm hQ.b13 hQ.a3.symm hQ.b31 hf1 he2.symm with g | g
  · exact het g
  · subst g; exact hinc u h1.symm he1.symm h2.symm

include hK in
lemma tB_g1 (hQ : IsQ G t x1 x2 x3 y12 y13 y23) (m : ℕ)
    (ht : G.dist μ t = m + 1) (hx1 : G.dist μ x1 = m) (hx2 : G.dist μ x2 = m + 2)
    (hx3 : G.dist μ x3 = m + 2) (hy12 : G.dist μ y12 = m + 1) (hy13 : G.dist μ y13 = m + 1)
    (hy23 : G.dist μ y23 = m + 3)
    (yB : ∀ u, G.Adj y12 u → G.Adj y23 u → u = x2) :
    ∀ a b, G.Adj x1 a → G.Adj a b → G.Adj b y23 →
      InQ t x1 x2 x3 y12 y13 y23 a ∧ InQ t x1 x2 x3 y12 y13 y23 b := by
  obtain ⟨h12, h13, h23, g1, g2, g3, k1, k2, k3⟩ := hQ.ne
  intro a b h1 h2 h3
  have la : G.dist μ a = m + 1 := by
    have := layer_adj hc hμ h1; have := layer_adj hc hμ h2; have := layer_adj hc hμ h3; omega
  have lb : G.dist μ b = m + 2 := by
    have := layer_adj hc hμ h2; have := layer_adj hc hμ h3; omega
  have hb : b = x2 ∨ b = x3 := by
    by_contra hb; push Not at hb
    have htb : ¬ G.Adj t b := fun h => by
      rcases cn hc hμ hK k3 h23 hQ.a2 hQ.a3 hQ.b23.symm hQ.b32.symm h h3.symm with f | f
      · exact hb.1 f
      · exact hb.2 f
    obtain ⟨e, he1, he2, hel⟩ := downEx hc hμ hb.1 (by omega) h3 hQ.b23
    have hd : G.dist b t = 3 := d3of hc hμ (ne_of_layer hc hμ (by omega)) (fun h => htb h.symm)
      (dle3 hc h2.symm h1.symm hQ.a1.symm) (by omega)
    have q1 := qual hc hμ (u := b) (v := t) (m := x1) 2 1 hd (by omega) (by omega)
      (dle2 hc h1 h2) (d1 hQ.a1.symm).le
    have het : e ≠ t := fun h => htb (h ▸ he1)
    obtain ⟨f, hf1, hf2, hfl⟩ := downEx hc hμ het (by omega) he2 hQ.a2
    have q2 := qual hc hμ (u := b) (v := t) (m := f) 2 1 hd (by omega) (by omega)
      (dle2 hc hf1 he1) (d1 hf2).le
    have hf := meetUn hc hμ q2 q1
    subst hf
    rcases cn hc hμ hK h12 k1 hQ.a1.symm hQ.b12 hQ.a2.symm hQ.b21 hf1 he2.symm with g | g
    · exact het g
    · subst g; exact hb.1 (yB b he1 h3.symm)
  rcases hb with hb | hb <;> rw [hb] at h2 ⊢
  · rcases cn hc hμ hK h12 k1 hQ.a1.symm hQ.b12 hQ.a2.symm hQ.b21 h1 h2.symm with g | g <;>
      rw [g] <;> simp only [InQ, eq_self_iff_true, true_or, or_true, and_self]
  · rcases cn hc hμ hK h13 k2 hQ.a1.symm hQ.b13 hQ.a3.symm hQ.b31 h1 h2.symm with g | g <;>
      rw [g] <;> simp only [InQ, eq_self_iff_true, true_or, or_true, and_self]

include hK in
lemma tB_g2 (hQ : IsQ G t x1 x2 x3 y12 y13 y23) (m : ℕ)
    (ht : G.dist μ t = m + 1) (hx1 : G.dist μ x1 = m) (hx2 : G.dist μ x2 = m + 2)
    (hx3 : G.dist μ x3 = m + 2) (hy12 : G.dist μ y12 = m + 1) (hy13 : G.dist μ y13 = m + 1)
    (hy23 : G.dist μ y23 = m + 3)
    (yA : ∀ w, G.Adj y12 w → G.Adj y13 w → w = x1) :
    ∀ a b, G.Adj x2 a → G.Adj a b → G.Adj b y13 →
      InQ t x1 x2 x3 y12 y13 y23 a ∧ InQ t x1 x2 x3 y12 y13 y23 b := by
  obtain ⟨h12, h13, h23, g1, g2, g3, k1, k2, k3⟩ := hQ.ne
  have hd23 : G.dist x2 y13 = 3 := d3of hc hμ (ne_of_layer hc hμ (by omega)) hQ.n2
    (dle3 hc hQ.b21 hQ.b12.symm hQ.b13) (by omega)
  have qx1 := qual hc hμ (u := x2) (v := y13) (m := x1) 2 1 hd23 (by omega) (by omega)
    (dle2 hc hQ.a1.symm hQ.a2) (d1 hQ.b13).le
  have core : ∀ b e, G.dist μ b = m + 2 → G.Adj b y13 → b ≠ x3 → G.Adj e b → G.Adj e x2 →
      G.dist μ e = m + 1 → False := by
    intro b e lb hb hbx3 he1 he2 le
    have htb : ¬ G.Adj t b := fun h => by
      rcases cn hc hμ hK k2 h13 hQ.a1 hQ.a3 hQ.b13.symm hQ.b31.symm h hb.symm with f | f
      · subst f; omega
      · exact hbx3 f
    have hd : G.dist b t = 3 := d3of hc hμ (ne_of_layer hc hμ (by omega)) (fun h => htb h.symm)
      (dle3 hc hb hQ.b13.symm hQ.a1.symm) (by omega)
    have q1 := qual hc hμ (u := b) (v := t) (m := x1) 2 1 hd (by omega) (by omega)
      (dle2 hc hQ.b13 hb.symm) (d1 hQ.a1.symm).le
    have het : e ≠ t := fun h => htb (h ▸ he1)
    obtain ⟨f, hf1, hf2, hfl⟩ := downEx hc hμ het (by omega) he2 hQ.a2
    have q2 := qual hc hμ (u := b) (v := t) (m := f) 2 1 hd (by omega) (by omega)
      (dle2 hc hf1 he1) (d1 hf2).le
    have hf := meetUn hc hμ q2 q1
    subst hf
    rcases cn hc hμ hK h12 k1 hQ.a1.symm hQ.b12 hQ.a2.symm hQ.b21 hf1 he2.symm with g | g
    · exact het g
    · subst g
      have := yA b he1 hb.symm; subst this; omega
  intro a b h1 h2 h3
  have hbx2 : b ≠ x2 := fun e => hQ.n2 (e ▸ h3)
  rcases layer_adj hc hμ h1 with e | e
  · have lb : G.dist μ b = m + 2 := by
      have := layer_adj hc hμ h2; have := layer_adj hc hμ h3; omega
    by_cases hbx3 : b = x3
    · rw [hbx3] at h2 ⊢
      have := upUn hc hμ h23 (by omega) h1 h2.symm (by omega) hQ.b23 hQ.b32 (by omega)
      rw [this]; simp only [InQ, eq_self_iff_true, true_or, or_true, and_self]
    · exfalso
      obtain ⟨u, hu1, hu2, hu3⟩ := downEx hc hμ hbx2 (by omega) h2.symm h1
      exact core b u lb h3 hbx3 hu1 hu2 (by omega)
  · rcases layer_adj hc hμ h2 with f | f
    · have lb : G.dist μ b = m + 2 := by omega
      by_cases hbx3 : b = x3
      · rw [hbx3] at h2 ⊢
        rcases cn hc hμ hK h23 k3 hQ.a2.symm hQ.b23 hQ.a3.symm hQ.b32 h1 h2.symm with g | g <;>
          rw [g] <;> simp only [InQ, eq_self_iff_true, true_or, or_true, and_self]
      · exact (core b a lb h3 hbx3 h2 h1.symm (by omega)).elim
    · have qb := qual hc hμ (u := x2) (v := y13) (m := b) 2 1 hd23 (by omega) (by omega)
        (dle2 hc h2.symm h1.symm) (d1 h3).le
      have := meetUn hc hμ qb qx1; subst this
      rcases cn hc hμ hK h12 k1 hQ.a1.symm hQ.b12 hQ.a2.symm hQ.b21 h2.symm h1 with g | g <;>
        rw [g] <;> simp only [InQ, eq_self_iff_true, true_or, or_true, and_self]

include hK in
lemma convB (hQ : IsQ G t x1 x2 x3 y12 y13 y23)
    (hinc : ∀ z, G.Adj z y12 → G.Adj z y13 → G.Adj z y23 → False) (m : ℕ)
    (ht : G.dist μ t = m + 1) (hx1 : G.dist μ x1 = m) (hx2 : G.dist μ x2 = m + 2)
    (hx3 : G.dist μ x3 = m + 2) (hy12 : G.dist μ y12 = m + 1) (hy13 : G.dist μ y13 = m + 1)
    (hy23 : G.dist μ y23 = m + 3) :
    ∀ a b, InQ t x1 x2 x3 y12 y13 y23 a → InQ t x1 x2 x3 y12 y13 y23 b →
      POK G (InQ t x1 x2 x3 y12 y13 y23) a b := by
  have Q23 := hQ.swap23 hc hμ
  have hinc' : ∀ z, G.Adj z y13 → G.Adj z y12 → G.Adj z y23 → False :=
    fun z a b c => hinc z b a c
  have yA := tB_y1 hc hμ hQ hinc m ht hx1 hx2 hx3 hy12 hy13 hy23
  have yB := tB_y2 hc hμ hK hQ hinc m ht hx1 hx2 hx3 hy12 hy13 hy23
  have yC := tB_y2 hc hμ hK Q23 hinc' m ht hx1 hx3 hx2 hy13 hy12 hy23
  have gA := tB_g1 hc hμ hK hQ m ht hx1 hx2 hx3 hy12 hy13 hy23 yB
  have gB := tB_g2 hc hμ hK hQ m ht hx1 hx2 hx3 hy12 hy13 hy23 yA
  have gC' := tB_g2 hc hμ hK Q23 m ht hx1 hx3 hx2 hy13 hy12 hy23 (fun w a b => yA w b a)
  refine conv_of_facts hc hμ hK hQ yA yB yC gA gB (fun a b h1 h2 h3 => ?_)
  have := gC' a b h1 h2 h3; exact ⟨inQ23.mp this.1, inQ23.mp this.2⟩

/-! #### The two impossible layer patterns. -/
lemma noK3 (hQ : IsQ G t x1 x2 x3 y12 y13 y23)
    (hinc : ∀ z, G.Adj z y12 → G.Adj z y13 → G.Adj z y23 → False) (m : ℕ)
    (hx1 : G.dist μ x1 = m + 1) (hx2 : G.dist μ x2 = m + 1) (hx3 : G.dist μ x3 = m + 1)
    (hy12 : G.dist μ y12 = m) (hy13 : G.dist μ y13 = m) (hy23 : G.dist μ y23 = m) : False := by
  obtain ⟨h12, h13, h23, g1, g2, g3, k1, k2, k3⟩ := hQ.ne
  obtain ⟨d1', ha1, ha2, ha3⟩ := downEx hc hμ g1 (by omega) hQ.b12.symm hQ.b13.symm
  obtain ⟨d2', hb1, hb2, hb3⟩ := downEx hc hμ g2 (by omega) hQ.b21.symm hQ.b23.symm
  obtain ⟨d3', hc1, hc2, hc3⟩ := downEx hc hμ g3 (by omega) hQ.b31.symm hQ.b32.symm
  have lt := layer_adj hc hμ hQ.a1
  have hd1 : G.dist x1 y23 = 3 := d3of hc hμ (ne_of_layer hc hμ (by omega)) hQ.n1
    (dle3 hc hQ.a1.symm hQ.a2 hQ.b23) (by omega)
  have q2 := qual hc hμ (u := x1) (v := y23) (m := d2') 2 1 hd1 (by omega) (by omega)
    (dle2 hc hb1 hQ.b12.symm) (d1 hb2).le
  have q3 := qual hc hμ (u := x1) (v := y23) (m := d3') 2 1 hd1 (by omega) (by omega)
    (dle2 hc hc1 hQ.b13.symm) (d1 hc2).le
  have e23 := meetUn hc hμ q2 q3
  have hd2 : G.dist x2 y13 = 3 := d3of hc hμ (ne_of_layer hc hμ (by omega)) hQ.n2
    (dle3 hc hQ.a2.symm hQ.a1 hQ.b13) (by omega)
  have r1 := qual hc hμ (u := x2) (v := y13) (m := d1') 2 1 hd2 (by omega) (by omega)
    (dle2 hc ha1 hQ.b21.symm) (d1 ha2).le
  have r3 := qual hc hμ (u := x2) (v := y13) (m := d3') 2 1 hd2 (by omega) (by omega)
    (dle2 hc hc2 hQ.b23.symm) (d1 hc1).le
  have e13 := meetUn hc hμ r1 r3
  subst e13; subst e23
  exact hinc _ ha1 ha2 hb2

include hK in
lemma noK2 (hQ : IsQ G t x1 x2 x3 y12 y13 y23)
    (hinc : ∀ z, G.Adj z y12 → G.Adj z y13 → G.Adj z y23 → False) (m : ℕ)
    (ht : G.dist μ t = m + 2) (hx1 : G.dist μ x1 = m + 1) (hx2 : G.dist μ x2 = m + 1)
    (hx3 : G.dist μ x3 = m + 3) (hy12 : G.dist μ y12 = m) (hy13 : G.dist μ y13 = m + 2)
    (hy23 : G.dist μ y23 = m + 2) : False := by
  obtain ⟨h12, h13, h23, g1, g2, g3, k1, k2, k3⟩ := hQ.ne
  obtain ⟨d, hd1, hd2, hdl⟩ := downEx hc hμ g3 (by omega) hQ.b31.symm hQ.b32.symm
  have hdx1 : d ≠ x1 := fun e => hQ.n1 (e ▸ hd2)
  obtain ⟨f, hf1, hf2, hfl⟩ := downEx hc hμ hdx1 (by omega) hd1 hQ.b13
  have hd : G.dist x1 y23 = 3 := d3of hc hμ (ne_of_layer hc hμ (by omega)) hQ.n1
    (dle3 hc hQ.a1.symm hQ.a2 hQ.b23) (by omega)
  have q1 := qual hc hμ (u := x1) (v := y23) (m := y12) 1 2 hd (by omega) (by omega)
    (d1 hQ.b12.symm).le (dle2 hc hQ.b21.symm hQ.b23)
  have q2 := qual hc hμ (u := x1) (v := y23) (m := f) 1 2 hd (by omega) (by omega)
    (d1 hf2).le (dle2 hc hf1 hd2)
  have := meetUn hc hμ q2 q1; subst this
  exact hinc d hf1.symm hd1 hd2

/-! #### Layers of the `yij`. -/
include hK in
lemma yDown {xi xj y : V} (hne : xi ≠ xj) (hty : t ≠ y) (ha : G.Adj t xi) (hb : G.Adj t xj)
    (hc' : G.Adj xi y) (hd : G.Adj xj y)
    (h1 : G.dist μ xi + 1 = G.dist μ t) (h2 : G.dist μ xj + 1 = G.dist μ t) :
    G.dist μ y + 2 = G.dist μ t := by
  obtain ⟨u, hu1, hu2, hu3⟩ := downEx hc hμ hne (by omega) ha.symm hb.symm
  rcases cn hc hμ hK hne hty ha.symm hc' hb.symm hd hu1.symm hu2.symm with e | e
  · subst e; omega
  · subst e; omega

lemma yUp {xi xj y : V} (hne : xi ≠ xj) (hty : t ≠ y) (ha : G.Adj t xi) (hb : G.Adj t xj)
    (hc' : G.Adj xi y) (hd : G.Adj xj y)
    (h1 : G.dist μ t + 1 = G.dist μ xi) (h2 : G.dist μ t + 1 = G.dist μ xj) :
    G.dist μ y = G.dist μ t + 2 := by
  rcases layer_adj hc hμ hc' with e | e
  · omega
  · exfalso
    exact hty (downUn hc hμ hne (by omega) hc'.symm hd.symm (by omega) ha hb h1).symm

lemma yMix {xi xj y : V} (hc' : G.Adj xi y) (hd : G.Adj xj y)
    (h1 : G.dist μ xi + 1 = G.dist μ t) (h2 : G.dist μ t + 1 = G.dist μ xj) :
    G.dist μ y = G.dist μ t := by
  have := layer_adj hc hμ hc'; have := layer_adj hc hμ hd; omega

include hK in
/-- **L1.** In a `K_{2,3}`-free graph with a medico vertex, every incomplete induced `Q3^-` is convex. -/
theorem L1 (hQ : IsQ G t x1 x2 x3 y12 y13 y23)
    (hinc : ∀ z, G.Adj z y12 → G.Adj z y13 → G.Adj z y23 → False) :
    ∀ a b, InQ t x1 x2 x3 y12 y13 y23 a → InQ t x1 x2 x3 y12 y13 y23 b →
      POK G (InQ t x1 x2 x3 y12 y13 y23) a b := by
  obtain ⟨h12, h13, h23, g1, g2, g3, k1, k2, k3⟩ := hQ.ne
  have Q12 := hQ.swap12 hc hμ
  have Q13 := hQ.swap13 hc hμ
  have Q23 := hQ.swap23 hc hμ
  rcases layer_adj hc hμ hQ.a1 with e1 | e1 <;> rcases layer_adj hc hμ hQ.a2 with e2 | e2 <;>
    rcases layer_adj hc hμ hQ.a3 with e3 | e3
  · -- + + +
    exact convA hc hμ hK hQ hinc _ rfl e1.symm e2.symm e3.symm
      (yUp hc hμ h12 k1 hQ.a1 hQ.a2 hQ.b12 hQ.b21 e1 e2)
      (yUp hc hμ h13 k2 hQ.a1 hQ.a3 hQ.b13 hQ.b31 e1 e3)
      (yUp hc hμ h23 k3 hQ.a2 hQ.a3 hQ.b23 hQ.b32 e2 e3)
  · -- + + -   (x3 down): swap13
    have l12 := yUp hc hμ h12 k1 hQ.a1 hQ.a2 hQ.b12 hQ.b21 e1 e2
    have l13 := yMix hc hμ hQ.b31 hQ.b13 e3 e1
    have l23 := yMix hc hμ hQ.b32 hQ.b23 e3 e2
    have := convB hc hμ hK Q13 (fun z a b c => hinc z c b a) (G.dist μ x3) (by omega) rfl
      (by omega) (by omega) (by omega) (by omega) (by omega)
    intro a b ha hb
    exact POK_mono (fun w h => inQ13.mp h) (this a b (inQ13.mpr ha) (inQ13.mpr hb))
  · -- + - +   (x2 down): swap12
    have l13 := yUp hc hμ h13 k2 hQ.a1 hQ.a3 hQ.b13 hQ.b31 e1 e3
    have l12 := yMix hc hμ hQ.b21 hQ.b12 e2 e1
    have l23 := yMix hc hμ hQ.b23 hQ.b32 e2 e3
    have := convB hc hμ hK Q12 (fun z a b c => hinc z a c b) (G.dist μ x2) (by omega) rfl
      (by omega) (by omega) (by omega) (by omega) (by omega)
    intro a b ha hb
    exact POK_mono (fun w h => inQ12.mp h) (this a b (inQ12.mpr ha) (inQ12.mpr hb))
  · -- + - -   (x2, x3 down, x1 up): swap13 then noK2
    exfalso
    have l23 := yDown hc hμ hK h23 k3 hQ.a2 hQ.a3 hQ.b23 hQ.b32 e2 e3
    have l12 := yMix hc hμ hQ.b21 hQ.b12 e2 e1
    have l13 := yMix hc hμ hQ.b31 hQ.b13 e3 e1
    exact noK2 hc hμ hK Q13 (fun z a b c => hinc z c b a) (G.dist μ y23) (by omega) (by omega)
      (by omega) (by omega) rfl (by omega) (by omega)
  · -- - + +   type B directly
    have l23 := yUp hc hμ h23 k3 hQ.a2 hQ.a3 hQ.b23 hQ.b32 e2 e3
    have l12 := yMix hc hμ hQ.b12 hQ.b21 e1 e2
    have l13 := yMix hc hμ hQ.b13 hQ.b31 e1 e3
    exact convB hc hμ hK hQ hinc (G.dist μ x1) (by omega) rfl (by omega) (by omega) (by omega)
      (by omega) (by omega)
  · -- - + -   (x1, x3 down, x2 up): swap23 then noK2
    exfalso
    have l13 := yDown hc hμ hK h13 k2 hQ.a1 hQ.a3 hQ.b13 hQ.b31 e1 e3
    have l12 := yMix hc hμ hQ.b12 hQ.b21 e1 e2
    have l23 := yMix hc hμ hQ.b32 hQ.b23 e3 e2
    exact noK2 hc hμ hK Q23 (fun z a b c => hinc z b a c) (G.dist μ y13) (by omega) (by omega)
      (by omega) (by omega) rfl (by omega) (by omega)
  · -- - - +
    exfalso
    have l12 := yDown hc hμ hK h12 k1 hQ.a1 hQ.a2 hQ.b12 hQ.b21 e1 e2
    have l13 := yMix hc hμ hQ.b13 hQ.b31 e1 e3
    have l23 := yMix hc hμ hQ.b23 hQ.b32 e2 e3
    exact noK2 hc hμ hK hQ hinc (G.dist μ y12) (by omega) (by omega) (by omega) (by omega) rfl
      (by omega) (by omega)
  · -- - - -
    exfalso
    have l12 := yDown hc hμ hK h12 k1 hQ.a1 hQ.a2 hQ.b12 hQ.b21 e1 e2
    have l13 := yDown hc hμ hK h13 k2 hQ.a1 hQ.a3 hQ.b13 hQ.b31 e1 e3
    have l23 := yDown hc hμ hK h23 k3 hQ.a2 hQ.a3 hQ.b23 hQ.b32 e2 e3
    exact noK3 hc hμ hQ hinc (G.dist μ y12) (by omega) (by omega) (by omega) rfl (by omega)
      (by omega)

end med
end P52
