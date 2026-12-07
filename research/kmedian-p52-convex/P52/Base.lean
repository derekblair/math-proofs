import Mathlib

open Finset SimpleGraph

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace P52

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def I (G : SimpleGraph V) (a b : V) : Finset V :=
  univ.filter (fun w => G.dist a w + G.dist w b = G.dist a b)

def Medico (G : SimpleGraph V) (μ : V) : Prop :=
  ∀ u v, u ≠ μ → v ≠ μ → u ≠ v → (I G μ u ∩ I G μ v ∩ I G u v).card = 1

def K23free (G : SimpleGraph V) : Prop :=
  ∀ a b c1 c2 c3 : V, a ≠ b → c1 ≠ c2 → c1 ≠ c3 → c2 ≠ c3 →
    G.Adj a c1 → G.Adj a c2 → G.Adj a c3 → G.Adj b c1 → G.Adj b c2 → G.Adj b c3 → False

/-- Induced `Q3^-`: centre `t`, neighbours `x1 x2 x3`, and `yij` adjacent to `xi, xj`. -/
structure IsQ (G : SimpleGraph V) (t x1 x2 x3 y12 y13 y23 : V) : Prop where
  a1 : G.Adj t x1
  a2 : G.Adj t x2
  a3 : G.Adj t x3
  b12 : G.Adj x1 y12
  b21 : G.Adj x2 y12
  b13 : G.Adj x1 y13
  b31 : G.Adj x3 y13
  b23 : G.Adj x2 y23
  b32 : G.Adj x3 y23
  n1 : ¬ G.Adj x1 y23
  n2 : ¬ G.Adj x2 y13
  n3 : ¬ G.Adj x3 y12
  n4 : ¬ G.Adj t y12
  n5 : ¬ G.Adj t y13
  n6 : ¬ G.Adj t y23
  n7 : ¬ G.Adj x1 x2
  n8 : ¬ G.Adj x1 x3
  n9 : ¬ G.Adj x2 x3
  n10 : ¬ G.Adj y12 y13
  n11 : ¬ G.Adj y12 y23
  n12 : ¬ G.Adj y13 y23

def InQ (t x1 x2 x3 y12 y13 y23 w : V) : Prop :=
  w = t ∨ w = x1 ∨ w = x2 ∨ w = x3 ∨ w = y12 ∨ w = y13 ∨ w = y23

/-- `w` lies in `I(a,b)` only if `P w`. -/
def POK (G : SimpleGraph V) (P : V → Prop) (a b : V) : Prop :=
  ∀ w, G.dist a w + G.dist w b = G.dist a b → P w

variable {G : SimpleGraph V}

lemma d1 {u v : V} (h : G.Adj u v) : G.dist u v = 1 := dist_eq_one_iff_adj.mpr h

lemma mem_I {a b w : V} : w ∈ I G a b ↔ G.dist a w + G.dist w b = G.dist a b := by
  simp [I]

lemma POK.symm {P : V → Prop} {a b : V} (h : POK G P a b) : POK G P b a := by
  intro w hw; apply h w; rw [SimpleGraph.dist_comm (u := a), SimpleGraph.dist_comm (u := w) (v := b),
    SimpleGraph.dist_comm (u := a)]; omega

section conn
variable (hc : G.Connected)
include hc

lemma dz {u v : V} : G.dist u v = 0 ↔ u = v := hc.dist_eq_zero_iff

lemma tri (u v w : V) : G.dist u w ≤ G.dist u v + G.dist v w := hc.dist_triangle

lemma dle2 {a b c : V} (h1 : G.Adj a b) (h2 : G.Adj b c) : G.dist a c ≤ 2 := by
  have := tri hc a b c; rw [d1 h1, d1 h2] at this; omega

lemma dle3 {a b c e : V} (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c e) : G.dist a e ≤ 3 := by
  have := tri hc a c e; have := dle2 hc h1 h2; rw [d1 h3] at *; omega

lemma step {u v : V} (h : u ≠ v) : ∃ w, G.Adj v w ∧ G.dist u w + 1 = G.dist u v := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v u
  rcases p with _ | ⟨hadj, q⟩
  · exact (h rfl).elim
  · rename_i w
    refine ⟨w, hadj, ?_⟩
    rw [Walk.length_cons] at hp
    have h1 := dist_le q
    have h2 := tri hc v w u
    rw [d1 hadj] at h2
    rw [SimpleGraph.dist_comm (u := u), SimpleGraph.dist_comm (u := u)]
    omega

lemma two_path {a b : V} (h : G.dist a b = 2) : ∃ c, G.Adj a c ∧ G.Adj c b := by
  have hne : b ≠ a := by intro e; subst e; simp at h
  obtain ⟨c, hc1, hc2⟩ := step hc hne
  refine ⟨c, hc1, ?_⟩
  have h' : G.dist b a = 2 := by rw [SimpleGraph.dist_comm]; exact h
  have : G.dist b c = 1 := by omega
  exact (dist_eq_one_iff_adj.mp this).symm

lemma POK_self {P : V → Prop} {a : V} (ha : P a) : POK G P a a := by
  intro w hw; simp only [SimpleGraph.dist_self] at hw
  have : a = w := (dz hc).mp (by omega)
  exact this ▸ ha

lemma POK_adj {P : V → Prop} {a b : V} (h : G.Adj a b) (ha : P a) (hb : P b) : POK G P a b := by
  intro w hw; rw [d1 h] at hw
  rcases Nat.eq_zero_or_pos (G.dist a w) with e | e
  · exact ((dz hc).mp e) ▸ ha
  · have : G.dist w b = 0 := by omega
    exact ((dz hc).mp this).symm ▸ hb

lemma POK_two {P : V → Prop} {a b : V} (hd : G.dist a b = 2) (ha : P a) (hb : P b)
    (h1 : ∀ w, G.Adj a w → G.Adj w b → P w) : POK G P a b := by
  intro w hw; rw [hd] at hw
  rcases Nat.lt_or_ge (G.dist a w) 1 with e | e
  · exact ((dz hc).mp (by omega : G.dist a w = 0)) ▸ ha
  rcases Nat.lt_or_ge (G.dist w b) 1 with f | f
  · exact ((dz hc).mp (by omega : G.dist w b = 0)).symm ▸ hb
  exact h1 w (dist_eq_one_iff_adj.mp (by omega)) (dist_eq_one_iff_adj.mp (by omega))

lemma POK_three {P : V → Prop} {a b : V} (hd : G.dist a b = 3) (ha : P a) (hb : P b)
    (h2 : ∀ p q, G.Adj a p → G.Adj p q → G.Adj q b → P p ∧ P q) : POK G P a b := by
  intro w hw; rw [hd] at hw
  rcases Nat.lt_or_ge (G.dist a w) 1 with e | e
  · exact ((dz hc).mp (by omega : G.dist a w = 0)) ▸ ha
  rcases Nat.lt_or_ge (G.dist w b) 1 with f | f
  · exact ((dz hc).mp (by omega : G.dist w b = 0)).symm ▸ hb
  rcases Nat.lt_or_ge (G.dist a w) 2 with g | g
  · have haw : G.Adj a w := dist_eq_one_iff_adj.mp (by omega)
    obtain ⟨c, h1, h2'⟩ := two_path hc (by omega : G.dist w b = 2)
    exact (h2 w c haw h1 h2').1
  · have hwb : G.Adj w b := dist_eq_one_iff_adj.mp (by omega)
    obtain ⟨c, h1, h2'⟩ := two_path hc (by omega : G.dist a w = 2)
    exact (h2 c w h1 h2' hwb).2

end conn

/-! ### Consequences of a medico vertex -/

def Meet (G : SimpleGraph V) (μ u v m : V) : Prop :=
  G.dist μ m + G.dist m u = G.dist μ u ∧ G.dist μ m + G.dist m v = G.dist μ v ∧
    G.dist u m + G.dist m v = G.dist u v

section med
variable {μ : V} (hc : G.Connected) (hμ : Medico G μ)
include hc hμ

lemma layer_adj {u v : V} (h : G.Adj u v) :
    G.dist μ u + 1 = G.dist μ v ∨ G.dist μ v + 1 = G.dist μ u := by
  have h1 := h.diff_dist_adj (u := μ)
  have huv : u ≠ v := h.ne
  rcases h1 with h1 | h1 | h1
  · exfalso
    have hu : u ≠ μ := by
      intro e; subst e
      have : G.dist u v = 0 := by rw [h1]; simp
      exact huv ((dz hc).mp this)
    have hv : v ≠ μ := by
      intro e; subst e
      have : G.dist v u = 0 := by rw [← h1]; simp
      exact huv ((dz hc).mp this).symm
    have hcard := hμ u v hu hv huv
    obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (I G μ u ∩ I G μ v ∩ I G u v).card)
    simp only [mem_inter, mem_I] at hw
    obtain ⟨⟨hw1, hw2⟩, hw3⟩ := hw
    rw [d1 h] at hw3
    have : G.dist u w = 0 ∨ G.dist w v = 0 := by omega
    rcases this with e | e
    · have := (dz hc).mp e; subst this
      rw [d1 h] at hw2; omega
    · have := (dz hc).mp e; subst this
      rw [d1 h.symm] at hw1; omega
  · left; omega
  · right
    have hpos : 0 < G.dist μ u := by
      rcases Nat.eq_zero_or_pos (G.dist μ u) with e | e
      · exfalso
        have := (dz hc).mp e; subst this
        rw [e] at h1
        have : G.dist μ v = 0 := by simpa using h1
        exact huv ((dz hc).mp this)
      · exact e
    omega

lemma walk_parity {u v : V} (p : G.Walk u v) :
    (p.length + G.dist μ u + G.dist μ v) % 2 = 0 := by
  induction p with
  | nil => rw [Walk.length_nil]; omega
  | cons h q ih =>
    rw [Walk.length_cons]
    rcases layer_adj hc hμ h with e | e <;> omega

lemma dist_parity (u v : V) : (G.dist u v + G.dist μ u + G.dist μ v) % 2 = 0 := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
  have := walk_parity hc hμ p
  rw [hp] at this; exact this

/-- Bipartite: distances from any root change by exactly one along an edge. -/
lemma adjr (r : V) {a b : V} (h : G.Adj a b) :
    G.dist r a + 1 = G.dist r b ∨ G.dist r b + 1 = G.dist r a := by
  have h1 := h.diff_dist_adj (u := r)
  have p1 := dist_parity hc hμ r a
  have p2 := dist_parity hc hμ r b
  have l := layer_adj hc hμ h
  rcases h1 with h1 | h1 | h1 <;> omega

lemma noTri {a b c : V} (h1 : G.Adj a b) (h2 : G.Adj b c) : ¬ G.Adj a c := by
  intro h3
  have := layer_adj hc hμ h1; have := layer_adj hc hμ h2; have := layer_adj hc hμ h3; omega

lemma ne_of_layer {a b : V} (h : G.dist μ a ≠ G.dist μ b) : a ≠ b := by
  rintro rfl; exact h rfl

lemma meetUn {u v m1 m2 : V} (h1 : Meet G μ u v m1) (h2 : Meet G μ u v m2) : m1 = m2 := by
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨b1, b2, b3⟩ := h2
  by_cases huv : u = v
  · subst huv
    rw [SimpleGraph.dist_self] at a3 b3
    have e1 : G.dist u m1 = 0 := by omega
    have e2 : G.dist u m2 = 0 := by omega
    exact ((dz hc).mp e1).symm.trans ((dz hc).mp e2)
  by_cases hu : u = μ
  · subst hu
    rw [SimpleGraph.dist_self] at a1 b1
    have e1 : G.dist u m1 = 0 := by omega
    have e2 : G.dist u m2 = 0 := by omega
    exact ((dz hc).mp e1).symm.trans ((dz hc).mp e2)
  by_cases hv : v = μ
  · subst hv
    rw [SimpleGraph.dist_self] at a2 b2
    have e1 : G.dist v m1 = 0 := by omega
    have e2 : G.dist v m2 = 0 := by omega
    exact ((dz hc).mp e1).symm.trans ((dz hc).mp e2)
  have hcard := hμ u v hu hv huv
  have m1m : m1 ∈ I G μ u ∩ I G μ v ∩ I G u v := by simp only [mem_inter, mem_I]; exact ⟨⟨a1, a2⟩, a3⟩
  have m2m : m2 ∈ I G μ u ∩ I G μ v ∩ I G u v := by simp only [mem_inter, mem_I]; exact ⟨⟨b1, b2⟩, b3⟩
  exact card_le_one.mp (by omega) _ m1m _ m2m

lemma meetEx (u v : V) : ∃ m, Meet G μ u v m := by
  by_cases huv : u = v
  · subst huv; exact ⟨u, by simp [Meet]⟩
  by_cases hu : u = μ
  · subst hu; exact ⟨u, by simp [Meet]⟩
  by_cases hv : v = μ
  · subst hv; refine ⟨v, ?_⟩; simp [Meet, SimpleGraph.dist_comm]
  have hcard := hμ u v hu hv huv
  obtain ⟨m, hm⟩ := card_pos.mp (by omega : 0 < (I G μ u ∩ I G μ v ∩ I G u v).card)
  simp only [mem_inter, mem_I] at hm
  exact ⟨m, hm.1.1, hm.1.2, hm.2⟩

lemma qual {u v m : V} (a b : ℕ) (hd : G.dist u v = a + b) (h1 : G.dist μ m + a = G.dist μ u)
    (h2 : G.dist μ m + b = G.dist μ v) (h3 : G.dist m u ≤ a) (h4 : G.dist m v ≤ b) :
    Meet G μ u v m := by
  have t1 := tri hc μ m u
  have t2 := tri hc μ m v
  refine ⟨by omega, by omega, ?_⟩
  rw [SimpleGraph.dist_comm (u := u)]; omega

lemma d2of {u v : V} (hne : u ≠ v) (h : G.dist u v ≤ 2)
    (hp : (G.dist μ u + G.dist μ v) % 2 = 0) : G.dist u v = 2 := by
  have := dist_parity hc hμ u v
  have h0 : G.dist u v ≠ 0 := fun e => hne ((dz hc).mp e)
  omega

lemma d3of {u v : V} (hne : u ≠ v) (hn : ¬ G.Adj u v) (h : G.dist u v ≤ 3)
    (hp : (G.dist μ u + G.dist μ v) % 2 = 1) : G.dist u v = 3 := by
  have := dist_parity hc hμ u v
  have h0 : G.dist u v ≠ 0 := fun e => hne ((dz hc).mp e)
  have h1 : G.dist u v ≠ 1 := fun e => hn (dist_eq_one_iff_adj.mp e)
  omega

lemma downEx {x z y : V} (hne : x ≠ z) (hl : G.dist μ x = G.dist μ z) (hx : G.Adj x y)
    (hz : G.Adj z y) : ∃ u, G.Adj u x ∧ G.Adj u z ∧ G.dist μ u + 1 = G.dist μ x := by
  have hd : G.dist x z = 2 := d2of hc hμ hne (dle2 hc hx hz.symm) (by omega)
  obtain ⟨m, m1, m2, m3⟩ := meetEx hc hμ x z
  rw [hd] at m3
  rw [SimpleGraph.dist_comm (u := m)] at m1
  have hm1 : G.dist x m = 1 := by
    rcases Nat.lt_or_ge (G.dist x m) 1 with e | e
    · have := (dz hc).mp (by omega : G.dist x m = 0); subst this; omega
    rcases Nat.lt_or_ge (G.dist m z) 1 with f | f
    · have := (dz hc).mp (by omega : G.dist m z = 0); subst this; omega
    omega
  have hm2 : G.dist m z = 1 := by omega
  exact ⟨m, (dist_eq_one_iff_adj.mp hm1).symm, dist_eq_one_iff_adj.mp hm2, by omega⟩

lemma downUn {x z a b : V} (hne : x ≠ z) (hl : G.dist μ x = G.dist μ z)
    (ha1 : G.Adj a x) (ha2 : G.Adj a z) (ha : G.dist μ a + 1 = G.dist μ x)
    (hb1 : G.Adj b x) (hb2 : G.Adj b z) (hb : G.dist μ b + 1 = G.dist μ x) : a = b := by
  have hd : G.dist x z = 2 := d2of hc hμ hne (dle2 hc ha1.symm ha2) (by omega)
  have q1 := qual hc hμ (u := x) (v := z) (m := a) 1 1 hd ha (by omega)
    (by rw [d1 ha1]) (by rw [d1 ha2])
  have q2 := qual hc hμ (u := x) (v := z) (m := b) 1 1 hd hb (by omega)
    (by rw [d1 hb1]) (by rw [d1 hb2])
  exact meetUn hc hμ q1 q2

lemma upUn {x z a b : V} (hne : x ≠ z) (hl : G.dist μ x = G.dist μ z)
    (ha1 : G.Adj x a) (ha2 : G.Adj z a) (ha : G.dist μ x + 1 = G.dist μ a)
    (hb1 : G.Adj x b) (hb2 : G.Adj z b) (hb : G.dist μ x + 1 = G.dist μ b) : a = b := by
  by_contra hab
  exact hne (downUn hc hμ hab (by omega) ha1 hb1 ha ha2 hb2 (by omega))

lemma cn (hK : K23free G) {a b c1 c2 w : V} (hab : a ≠ b) (h12 : c1 ≠ c2)
    (h1 : G.Adj a c1) (h2 : G.Adj a c2) (h3 : G.Adj b c1) (h4 : G.Adj b c2)
    (h5 : G.Adj a w) (h6 : G.Adj b w) : w = c1 ∨ w = c2 := by
  by_contra h; push Not at h
  exact hK a b c1 c2 w hab h12 (Ne.symm h.1) (Ne.symm h.2) h1 h2 h5 h3 h4 h6

/-- Build an `IsQ` from the nine edges and three cross non-edges. -/
lemma mkQ {t x1 x2 x3 y12 y13 y23 : V}
    (a1 : G.Adj t x1) (a2 : G.Adj t x2) (a3 : G.Adj t x3)
    (b12 : G.Adj x1 y12) (b21 : G.Adj x2 y12) (b13 : G.Adj x1 y13) (b31 : G.Adj x3 y13)
    (b23 : G.Adj x2 y23) (b32 : G.Adj x3 y23)
    (n1 : ¬ G.Adj x1 y23) (n2 : ¬ G.Adj x2 y13) (n3 : ¬ G.Adj x3 y12) :
    IsQ G t x1 x2 x3 y12 y13 y23 :=
  ⟨a1, a2, a3, b12, b21, b13, b31, b23, b32, n1, n2, n3,
    noTri hc hμ a1 b12, noTri hc hμ a1 b13, noTri hc hμ a2 b23,
    noTri hc hμ a1.symm a2, noTri hc hμ a1.symm a3, noTri hc hμ a2.symm a3,
    noTri hc hμ b12.symm b13, noTri hc hμ b21.symm b23, noTri hc hμ b31.symm b32⟩

end med
end P52
