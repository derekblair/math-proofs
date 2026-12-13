import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Markstrom17.Helpers
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Markstrom17.All

/-!
# Markström's theorem (`n ∈ {16, 17}`), regimes `h ∈ {3, 4}`
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Markstrom17

open SimpleGraph Finset Completion
open Royle15 (ddEdgesH1 ddEdgesH3 ddMEdgesH3)

universe u

section Normalizers34

/-! #### `h = 3` spec membership and `M`-edge facts -/

private def checkSpecsH3 : Bool :=
  ([16, 17] : List ℕ).all fun n =>
    ([0, 1, 2, 3] : List ℕ).all fun eM =>
      ([4, 5, 6, 7, 8] : List ℕ).all fun D0 =>
        ([4, 5, 6, 7, 8] : List ℕ).all fun D1 =>
          ([4, 5, 6, 7, 8] : List ℕ).all fun D2 =>
            if 1 + 2 * D0 ≤ n && 1 + 2 * D1 ≤ n && 1 + 2 * D2 ≤ n &&
               (D0 % 2 == 0 || 2 + 2 * D0 ≤ n) &&
               (D1 % 2 == 0 || 2 + 2 * D1 ≤ n) &&
               (D2 % 2 == 0 || 2 + 2 * D2 ≤ n) &&
               D0 + D1 + D2 ≤ n - 3 + eM &&
               (3 * (n - 3) + D0 + D1 + D2) % 2 == 0 &&
               (eM != 0 || (D1 ≤ D0 && D2 ≤ D1)) &&
               (eM != 1 || D1 ≤ D0) &&
               (eM != 2 || D2 ≤ D1) &&
               (eM != 3 || (D1 ≤ D0 && D2 ≤ D1)) &&
               !(n == 17 && eM == 0 && D0 == 4 && D1 == 4 && D2 == 4) then
              specsH3.contains (n, eM, D0, D1, D2, 0)
            else true

private theorem checkSpecsH3_eq_true : checkSpecsH3 = true := by decide +kernel


end Normalizers34

/-! ### Case `h = 3` (`n ∈ {16, 17}`) -/

section CaseH3

private theorem m17_exists_h3_canon {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinCounterexample G) (hh : #(highVerts G) = 3) :
    ∃ (eM : ℕ) (u₀ u₁ u₂ : V),
      eM ≤ 3 ∧ u₀ ≠ u₁ ∧ u₀ ≠ u₂ ∧ u₁ ≠ u₂ ∧ highVerts G = {u₀, u₁, u₂} ∧
      #(lowVertsOf G 2) = eM ∧
      (eM = 0 → G.degree u₁ ≤ G.degree u₀ ∧ G.degree u₂ ≤ G.degree u₁) ∧
      (eM = 1 → G.degree u₁ ≤ G.degree u₀) ∧
      (eM = 2 → G.degree u₂ ≤ G.degree u₁) ∧
      (eM = 3 → G.degree u₁ ≤ G.degree u₀ ∧ G.degree u₂ ≤ G.degree u₁) ∧
      (∀ (hu₀ : u₀ ∈ highVerts G) (hu₁ : u₁ ∈ highVerts G) (hu₂ : u₂ ∈ highVerts G),
        ((doublingGraph G).Adj ⟨u₀, hu₀⟩ ⟨u₁, hu₁⟩ ↔ 1 ≤ eM) ∧
        ((doublingGraph G).Adj ⟨u₀, hu₀⟩ ⟨u₂, hu₂⟩ ↔ 2 ≤ eM) ∧
        ((doublingGraph G).Adj ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↔ 3 ≤ eM)) := by
  obtain ⟨a, b, c, hab, hac, hbc, hH_abc⟩ := Finset.card_eq_three.mp hh
  have haH : a ∈ highVerts G := by rw [hH_abc]; simp
  have hbH : b ∈ highVerts G := by rw [hH_abc]; simp
  have hcH : c ∈ highVerts G := by rw [hH_abc]; simp
  set M := doublingGraph G
  have sort3 : ∀ (x y z : V), x ≠ y → x ≠ z → y ≠ z →
      ∃ p q r : V, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ ({p, q, r} : Finset V) = {x, y, z} ∧
        G.degree q ≤ G.degree p ∧ G.degree r ≤ G.degree q := by
    intro x y z hxy hxz hyz
    by_cases h1 : G.degree y ≤ G.degree x
    · by_cases h2 : G.degree z ≤ G.degree y
      · exact ⟨x, y, z, hxy, hxz, hyz, rfl, h1, h2⟩
      · by_cases h3 : G.degree z ≤ G.degree x
        · exact ⟨x, z, y, hxz, hxy, hyz.symm, by ext w; simp; tauto, h3, by omega⟩
        · exact ⟨z, x, y, hxz.symm, hyz.symm, hxy, by ext w; simp; tauto, by omega, h1⟩
    · by_cases h2 : G.degree z ≤ G.degree x
      · exact ⟨y, x, z, hxy.symm, hyz, hxz, by ext w; simp; tauto, by omega, h2⟩
      · by_cases h3 : G.degree z ≤ G.degree y
        · exact ⟨y, z, x, hyz, hxy.symm, hxz.symm, by ext w; simp; tauto, h3, by omega⟩
        · exact ⟨z, y, x, hyz.symm, hxz.symm, hxy.symm, by ext w; simp; tauto, by omega, by omega⟩
  have hcardM : ∀ (x y z : V) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (hH : highVerts G = {x, y, z})
      (hx : x ∈ highVerts G) (hy : y ∈ highVerts G) (hz : z ∈ highVerts G),
      #(lowVertsOf G 2) =
        (if M.Adj ⟨x, hx⟩ ⟨y, hy⟩ then 1 else 0) +
        (if M.Adj ⟨x, hx⟩ ⟨z, hz⟩ then 1 else 0) +
        (if M.Adj ⟨y, hy⟩ ⟨z, hz⟩ then 1 else 0) := by
    intro x y z hxy hxz hyz hH hx hy hz
    rw [hG.card_lowVertsOf_two_eq_card_edges]
    let e01 : Sym2 (highVerts G) := s(⟨x, hx⟩, ⟨y, hy⟩)
    let e02 : Sym2 (highVerts G) := s(⟨x, hx⟩, ⟨z, hz⟩)
    let e12 : Sym2 (highVerts G) := s(⟨y, hy⟩, ⟨z, hz⟩)
    have hne01 : e01 ≠ e02 := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hyz (congrArg Subtype.val h2)
      · exact hxz (congrArg Subtype.val h1)
    have hne02 : e01 ≠ e12 := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxy (congrArg Subtype.val h1)
      · exact hxz (congrArg Subtype.val h1)
    have hne12 : e02 ≠ e12 := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxy (congrArg Subtype.val h1)
      · exact hxz (congrArg Subtype.val h1)
    have hsub : M.edgeFinset = ({e01, e02, e12} : Finset _).filter (fun e => e ∈ M.edgeFinset) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro he; refine ⟨?_, he⟩
        induction e using Sym2.ind with
        | _ p q =>
          have hpq : p ≠ q := M.ne_of_adj (M.mem_edgeFinset.mp he)
          have hp : p.1 ∈ ({x, y, z} : Finset V) := hH ▸ p.2
          have hq : q.1 ∈ ({x, y, z} : Finset V) := hH ▸ q.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with hp | hp | hp <;> rcases hq with hq | hq | hq
          · exact (hpq (Subtype.ext (hp.trans hq.symm))).elim
          · rw [show p = ⟨x, hx⟩ from Subtype.ext hp, show q = ⟨y, hy⟩ from Subtype.ext hq]; exact Or.inl rfl
          · rw [show p = ⟨x, hx⟩ from Subtype.ext hp, show q = ⟨z, hz⟩ from Subtype.ext hq]; exact Or.inr (Or.inl rfl)
          · rw [show p = ⟨y, hy⟩ from Subtype.ext hp, show q = ⟨x, hx⟩ from Subtype.ext hq, Sym2.eq_swap]; exact Or.inl rfl
          · exact (hpq (Subtype.ext (hp.trans hq.symm))).elim
          · rw [show p = ⟨y, hy⟩ from Subtype.ext hp, show q = ⟨z, hz⟩ from Subtype.ext hq]; exact Or.inr (Or.inr rfl)
          · rw [show p = ⟨z, hz⟩ from Subtype.ext hp, show q = ⟨x, hx⟩ from Subtype.ext hq, Sym2.eq_swap]; exact Or.inr (Or.inl rfl)
          · rw [show p = ⟨z, hz⟩ from Subtype.ext hp, show q = ⟨y, hy⟩ from Subtype.ext hq, Sym2.eq_swap]; exact Or.inr (Or.inr rfl)
          · exact (hpq (Subtype.ext (hp.trans hq.symm))).elim
      · exact fun h => h.2
    rw [hsub, Finset.card_filter, Finset.sum_insert (by simp [hne01, hne02]),
      Finset.sum_insert (by simp [hne12]), Finset.sum_singleton]
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, e01, e02, e12]
    omega
  by_cases h1 : M.Adj ⟨a, haH⟩ ⟨b, hbH⟩ <;>
  by_cases h2 : M.Adj ⟨a, haH⟩ ⟨c, hcH⟩ <;>
  by_cases h3 : M.Adj ⟨b, hbH⟩ ⟨c, hcH⟩
  · obtain ⟨p, q, r, hpq, hpr, hqr, hset, hd1, hd2⟩ := sort3 a b c hab hac hbc
    have hHp : highVerts G = {p, q, r} := hH_abc.trans hset.symm
    have hall : ∀ (x y : highVerts G), x ≠ y → M.Adj x y := fun x y hxy => by
      have hx : x.1 ∈ ({a, b, c} : Finset V) := hH_abc ▸ x.2
      have hy : y.1 ∈ ({a, b, c} : Finset V) := hH_abc ▸ y.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy
      · exact (hxy (Subtype.ext (hx.trans hy.symm))).elim
      · rw [show x = ⟨a, haH⟩ from Subtype.ext hx, show y = ⟨b, hbH⟩ from Subtype.ext hy]; exact h1
      · rw [show x = ⟨a, haH⟩ from Subtype.ext hx, show y = ⟨c, hcH⟩ from Subtype.ext hy]; exact h2
      · rw [show x = ⟨b, hbH⟩ from Subtype.ext hx, show y = ⟨a, haH⟩ from Subtype.ext hy]; exact h1.symm
      · exact (hxy (Subtype.ext (hx.trans hy.symm))).elim
      · rw [show x = ⟨b, hbH⟩ from Subtype.ext hx, show y = ⟨c, hcH⟩ from Subtype.ext hy]; exact h3
      · rw [show x = ⟨c, hcH⟩ from Subtype.ext hx, show y = ⟨a, haH⟩ from Subtype.ext hy]; exact h2.symm
      · rw [show x = ⟨c, hcH⟩ from Subtype.ext hx, show y = ⟨b, hbH⟩ from Subtype.ext hy]; exact h3.symm
      · exact (hxy (Subtype.ext (hx.trans hy.symm))).elim
    have hpH : p ∈ highVerts G := by rw [hHp]; simp
    have hqH : q ∈ highVerts G := by rw [hHp]; simp
    have hrH : r ∈ highVerts G := by rw [hHp]; simp
    refine ⟨3, p, q, r, by omega, hpq, hpr, hqr, hHp, ?_,
      by omega, by omega, by omega, fun _ => ⟨hd1, hd2⟩, fun hp' hq' hr' =>
      ⟨by simp [hall ⟨p, hp'⟩ ⟨q, hq'⟩ (fun h => hpq (congrArg Subtype.val h))],
       by simp [hall ⟨p, hp'⟩ ⟨r, hr'⟩ (fun h => hpr (congrArg Subtype.val h))],
       by simp [hall ⟨q, hq'⟩ ⟨r, hr'⟩ (fun h => hqr (congrArg Subtype.val h))]⟩⟩
    rw [hcardM p q r hpq hpr hqr hHp hpH hqH hrH]
    simp [hall ⟨p, hpH⟩ ⟨q, hqH⟩ (fun h => hpq (congrArg Subtype.val h)),
      hall ⟨p, hpH⟩ ⟨r, hrH⟩ (fun h => hpr (congrArg Subtype.val h)),
      hall ⟨q, hqH⟩ ⟨r, hrH⟩ (fun h => hqr (congrArg Subtype.val h))]
  · by_cases hdeg : G.degree c ≤ G.degree b
    · refine ⟨2, a, b, c, by omega, hab, hac, hbc, hH_abc, ?_,
        by omega, by omega, fun _ => hdeg, by omega, fun _ _ _ => by simp [h1, h2, h3]⟩
      rw [hcardM a b c hab hac hbc hH_abc haH hbH hcH]; simp [h1, h2, h3]
    · have hH' : highVerts G = {a, c, b} := by rw [hH_abc]; ext w; simp; tauto
      refine ⟨2, a, c, b, by omega, hac, hab, hbc.symm, hH', ?_,
        by omega, by omega, fun _ => by omega, by omega, fun _ _ _ => by simp [h1, h2, h3, M.adj_comm]⟩
      rw [hcardM a c b hac hab hbc.symm hH' haH hcH hbH]; simp [h1, h2, h3, M.adj_comm]
  · by_cases hdeg : G.degree c ≤ G.degree a
    · have hH' : highVerts G = {b, a, c} := by rw [hH_abc]; ext w; simp; tauto
      refine ⟨2, b, a, c, by omega, hab.symm, hbc, hac, hH', ?_,
        by omega, by omega, fun _ => hdeg, by omega, fun _ _ _ => by simp [h1, h2, h3, M.adj_comm]⟩
      rw [hcardM b a c hab.symm hbc hac hH' hbH haH hcH]; simp [h1, h2, h3, M.adj_comm]
    · have hH' : highVerts G = {b, c, a} := by rw [hH_abc]; ext w; simp; tauto
      refine ⟨2, b, c, a, by omega, hbc, hab.symm, hac.symm, hH', ?_,
        by omega, by omega, fun _ => by omega, by omega, fun _ _ _ => by simp [h1, h2, h3, M.adj_comm]⟩
      rw [hcardM b c a hbc hab.symm hac.symm hH' hbH hcH haH]; simp [h1, h2, h3, M.adj_comm]
  · by_cases hdeg : G.degree b ≤ G.degree a
    · refine ⟨1, a, b, c, by omega, hab, hac, hbc, hH_abc, ?_,
        by omega, fun _ => hdeg, by omega, by omega, fun _ _ _ => by simp [h1, h2, h3]⟩
      rw [hcardM a b c hab hac hbc hH_abc haH hbH hcH]; simp [h1, h2, h3]
    · have hH' : highVerts G = {b, a, c} := by rw [hH_abc]; ext w; simp; tauto
      refine ⟨1, b, a, c, by omega, hab.symm, hbc, hac, hH', ?_,
        by omega, fun _ => by omega, by omega, by omega, fun _ _ _ => by simp [h1, h2, h3, M.adj_comm]⟩
      rw [hcardM b a c hab.symm hbc hac hH' hbH haH hcH]; simp [h1, h2, h3, M.adj_comm]
  · by_cases hdeg : G.degree b ≤ G.degree a
    · have hH' : highVerts G = {c, a, b} := by rw [hH_abc]; ext w; simp; tauto
      refine ⟨2, c, a, b, by omega, hac.symm, hbc.symm, hab, hH', ?_,
        by omega, by omega, fun _ => hdeg, by omega, fun _ _ _ => by simp [h1, h2, h3, M.adj_comm]⟩
      rw [hcardM c a b hac.symm hbc.symm hab hH' hcH haH hbH]; simp [h1, h2, h3, M.adj_comm]
    · have hH' : highVerts G = {c, b, a} := by rw [hH_abc]; ext w; simp; tauto
      refine ⟨2, c, b, a, by omega, hbc.symm, hac.symm, hab.symm, hH', ?_,
        by omega, by omega, fun _ => by omega, by omega, fun _ _ _ => by simp [h1, h2, h3, M.adj_comm]⟩
      rw [hcardM c b a hbc.symm hac.symm hab.symm hH' hcH hbH haH]; simp [h1, h2, h3, M.adj_comm]
  · by_cases hdeg : G.degree c ≤ G.degree a
    · have hH' : highVerts G = {a, c, b} := by rw [hH_abc]; ext w; simp; tauto
      refine ⟨1, a, c, b, by omega, hac, hab, hbc.symm, hH', ?_,
        by omega, fun _ => hdeg, by omega, by omega, fun _ _ _ => by simp [h1, h2, h3, M.adj_comm]⟩
      rw [hcardM a c b hac hab hbc.symm hH' haH hcH hbH]; simp [h1, h2, h3, M.adj_comm]
    · have hH' : highVerts G = {c, a, b} := by rw [hH_abc]; ext w; simp; tauto
      refine ⟨1, c, a, b, by omega, hac.symm, hbc.symm, hab, hH', ?_,
        by omega, fun _ => by omega, by omega, by omega, fun _ _ _ => by simp [h1, h2, h3, M.adj_comm]⟩
      rw [hcardM c a b hac.symm hbc.symm hab hH' hcH haH hbH]; simp [h1, h2, h3, M.adj_comm]
  · by_cases hdeg : G.degree c ≤ G.degree b
    · have hH' : highVerts G = {b, c, a} := by rw [hH_abc]; ext w; simp; tauto
      refine ⟨1, b, c, a, by omega, hbc, hab.symm, hac.symm, hH', ?_,
        by omega, fun _ => hdeg, by omega, by omega, fun _ _ _ => by simp [h1, h2, h3, M.adj_comm]⟩
      rw [hcardM b c a hbc hab.symm hac.symm hH' hbH hcH haH]; simp [h1, h2, h3, M.adj_comm]
    · have hH' : highVerts G = {c, b, a} := by rw [hH_abc]; ext w; simp; tauto
      refine ⟨1, c, b, a, by omega, hbc.symm, hac.symm, hab.symm, hH', ?_,
        by omega, fun _ => by omega, by omega, by omega, fun _ _ _ => by simp [h1, h2, h3, M.adj_comm]⟩
      rw [hcardM c b a hbc.symm hac.symm hab.symm hH' hcH hbH haH]; simp [h1, h2, h3, M.adj_comm]
  · obtain ⟨p, q, r, hpq, hpr, hqr, hset, hd1, hd2⟩ := sort3 a b c hab hac hbc
    have hHp : highVerts G = {p, q, r} := hH_abc.trans hset.symm
    have hnone : ∀ (x y : highVerts G), ¬M.Adj x y := fun x y hadj => by
      have hx : x.1 ∈ ({a, b, c} : Finset V) := hH_abc ▸ x.2
      have hy : y.1 ∈ ({a, b, c} : Finset V) := hH_abc ▸ y.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy
      · exact hadj.ne (Subtype.ext (hx.trans hy.symm))
      · exact h1 (by rwa [show x = ⟨a, haH⟩ from Subtype.ext hx, show y = ⟨b, hbH⟩ from Subtype.ext hy] at hadj)
      · exact h2 (by rwa [show x = ⟨a, haH⟩ from Subtype.ext hx, show y = ⟨c, hcH⟩ from Subtype.ext hy] at hadj)
      · exact h1 (by rw [show x = ⟨b, hbH⟩ from Subtype.ext hx, show y = ⟨a, haH⟩ from Subtype.ext hy] at hadj; exact hadj.symm)
      · exact hadj.ne (Subtype.ext (hx.trans hy.symm))
      · exact h3 (by rwa [show x = ⟨b, hbH⟩ from Subtype.ext hx, show y = ⟨c, hcH⟩ from Subtype.ext hy] at hadj)
      · exact h2 (by rw [show x = ⟨c, hcH⟩ from Subtype.ext hx, show y = ⟨a, haH⟩ from Subtype.ext hy] at hadj; exact hadj.symm)
      · exact h3 (by rw [show x = ⟨c, hcH⟩ from Subtype.ext hx, show y = ⟨b, hbH⟩ from Subtype.ext hy] at hadj; exact hadj.symm)
      · exact hadj.ne (Subtype.ext (hx.trans hy.symm))
    have hpH : p ∈ highVerts G := by rw [hHp]; simp
    have hqH : q ∈ highVerts G := by rw [hHp]; simp
    have hrH : r ∈ highVerts G := by rw [hHp]; simp
    refine ⟨0, p, q, r, by omega, hpq, hpr, hqr, hHp, ?_,
      fun _ => ⟨hd1, hd2⟩, by omega, by omega, by omega, fun _ _ _ => by simp [hnone]⟩
    rw [hcardM p q r hpq hpr hqr hHp hpH hqH hrH]; simp [hnone]

private def m17ExtraEdgesH3 (sub : ℕ) : List (ℕ × ℕ) :=
  match sub with
  | 2 => [(3, 4), (3, 7)]
  | 3 => [(3, 4), (3, 15)]
  | 4 => [(3, 4), (5, 6)]
  | _ => []

private theorem m17EdgesH3_zero_444 (sub : ℕ) :
    m17EdgesH3 0 4 4 4 sub =
      (List.range 4).map (fun i => (0, 3 + i)) ++
      (List.range 4).map (fun i => (1, 7 + i)) ++
      (List.range 4).map (fun i => (2, 11 + i)) ++
      m17ExtraEdgesH3 sub := by
  have hbase : ddEdgesH3 0 4 4 4 =
      (List.range 4).map (fun i => (0, 3 + i)) ++
      (List.range 4).map (fun i => (1, 7 + i)) ++
      (List.range 4).map (fun i => (2, 11 + i)) := by decide
  unfold m17EdgesH3 m17ExtraEdgesH3
  rw [hbase]
  match sub with
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 0 => simp
  | 1 => simp
  | _ + 5 => simp

private theorem false_of_h3_17_0_444 {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    (hcard17 : Fintype.card V = 17) (u₀ u₁ u₂ : V)
    (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu12 : u₁ ≠ u₂)
    (hH012 : highVerts G = {u₀, u₁, u₂})
    (hcardL2 : #(lowVertsOf G 2) = 0)
    (hD0_4 : G.degree u₀ = 4) (hD1_4 : G.degree u₁ = 4) (hD2_4 : G.degree u₂ = 4) : False := by
  have no4 : ¬HasCycleOfLength G 4 := fun h => hG.no_dyadic h.hasDyadicCycle_of_four
  have no8 : ¬HasCycleOfLength G 8 := fun h => hG.no_dyadic h.hasDyadicCycle_of_eight
  have no16 : ¬HasCycleOfLength G 16 := fun h => hG.no_dyadic ⟨4, by simpa using h⟩
  have hu₀H : u₀ ∈ highVerts G := by rw [hH012]; simp
  have hu₁H : u₁ ∈ highVerts G := by rw [hH012]; simp
  have hu₂H : u₂ ∈ highVerts G := by rw [hH012]; simp
  have hcommon_L2 : ∀ {x y z : V}, x ∈ highVerts G → y ∈ highVerts G → x ≠ y →
      G.Adj x z → G.Adj y z → z ∈ lowVertsOf G 2 := by
    intro x y z hx hy hxy hxz hyz
    have hzL : z ∈ lowVerts G := hG.adj_high_mem_low hx hxz
    refine mem_lowVertsOf.mpr ⟨mem_lowVerts.mp hzL, ?_⟩
    have hge2 : 2 ≤ #(Finset.univ.filter fun u => G.Adj z u ∧ 4 ≤ G.degree u) := by
      have hsub : ({x, y} : Finset V) ⊆ Finset.univ.filter fun u => G.Adj z u ∧ 4 ≤ G.degree u := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz.symm, mem_highVerts.mp hx⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz.symm, mem_highVerts.mp hy⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair hxy] at this; exact this
    have hle2 := hG.card_high_nbrs_le_two_of_low hzL
    omega
  have hL2_empty : lowVertsOf G 2 = ∅ := Finset.card_eq_zero.mp hcardL2
  let S0 := G.neighborFinset u₀
  let S1 := G.neighborFinset u₁
  let S2 := G.neighborFinset u₂
  have hS0c : #S0 = 4 := by rw [G.card_neighborFinset_eq_degree, hD0_4]
  have hS1c : #S1 = 4 := by rw [G.card_neighborFinset_eq_degree, hD1_4]
  have hS2c : #S2 = 4 := by rw [G.card_neighborFinset_eq_degree, hD2_4]
  have hdisj : ∀ {x y : V}, x ∈ highVerts G → y ∈ highVerts G → x ≠ y →
      Disjoint (G.neighborFinset x) (G.neighborFinset y) := fun hx hy hxy =>
    Finset.disjoint_left.mpr fun z hzx hzy => by
      have hz2 := hcommon_L2 hx hy hxy ((G.mem_neighborFinset _ _).mp hzx) ((G.mem_neighborFinset _ _).mp hzy)
      rw [hL2_empty] at hz2; exact Finset.notMem_empty z hz2
  have hdeg1_S0 : ∀ u ∈ S0, ∀ a ∈ S0, ∀ b ∈ S0, G.Adj u a → G.Adj u b → a = b :=
    fun u hu a ha b hb => neighbor_adj_unique_of_no_c4 no4
      ((G.mem_neighborFinset _ _).mp hu) ((G.mem_neighborFinset _ _).mp ha)
      ((G.mem_neighborFinset _ _).mp hb)
  obtain ⟨t0, N0, ht0, hN0_nd, hN0_len, hN0_mem, hN0_adj⟩ := m17_exists_matching_enum S0 hdeg1_S0
  rw [hS0c] at ht0 hN0_len
  -- Generic refutation helper for (17, 0, 4, 4, 4, sub)
  have do_sub : ∀ (sub : ℕ) (hsub : (17, 0, 4, 4, 4, sub) ∈ specsH3)
      (v₁ v₂ : V) (hv12_set : ({v₁, v₂} : Finset V) = {u₁, u₂}) (hv12_ne : v₁ ≠ v₂)
      (N1 N2 ext : List V)
      (hN1_len : N1.length = 4) (hN2_len : N2.length = 4)
      (hN1_mem : ∀ x, x ∈ N1 ↔ x ∈ G.neighborFinset v₁)
      (hN2_mem : ∀ x, x ∈ N2 ↔ x ∈ G.neighborFinset v₂)
      (L : List V) (hL_eq : L = [u₀, v₁, v₂] ++ N0 ++ N1 ++ N2 ++ ext) (hL_nd : L.Nodup)
      (hE_extra : ∀ p ∈ m17ExtraEdgesH3 sub,
        ∃ (h1 : p.1 < L.length) (h2 : p.2 < L.length), G.Adj L[p.1] L[p.2])
      (hN_all : ∀ p ∈ m17NonEdgesH3 sub, ∃ (h1 : p.1 < L.length) (h2 : p.2 < L.length), ¬G.Adj L[p.1] L[p.2]),
      False := by
    intro sub hsub v₁ v₂ hv12_set hv12_ne N1 N2 ext hN1_len hN2_len hN1_mem hN2_mem L hL_eq hL_nd hE_extra hN_all
    have hH_v : highVerts G = {u₀, v₁, v₂} := by rw [hH012, hv12_set]
    have hv1_deg : G.degree v₁ = 4 := by
      have hm : v₁ ∈ ({u₁, u₂} : Finset V) := by rw [← hv12_set]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl; exact hD1_4; exact hD2_4
    have hv2_deg : G.degree v₂ = 4 := by
      have hm : v₂ ∈ ({u₁, u₂} : Finset V) := by rw [← hv12_set]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl; exact hD1_4; exact hD2_4
    have hL_len_ge : 15 ≤ L.length := by
      rw [hL_eq]; simp [hN0_len, hN1_len, hN2_len]; omega
    have hL_len_le : L.length ≤ 17 := by
      rw [← hcard17, ← List.toFinset_card_of_nodup hL_nd, ← Finset.card_univ]; exact Finset.card_le_univ _
    let e : Fin 17 ≃ V := (Fin.castOrderIso hcard17.symm).toEquiv.trans (m17EquivOfPrefix L hL_nd)
    have he_lt : ∀ (i : ℕ) (hi : i < L.length) (hi17 : i < 17), e ⟨i, hi17⟩ = L[i] :=
      fun i hi hi17 => m17EquivOfPrefix_lt L hL_nd hi (by omega)
    have hL_0 : L[0]'(by omega) = u₀ := by simp [hL_eq]
    have hL_1 : L[1]'(by omega) = v₁ := by simp [hL_eq]
    have hL_2 : L[2]'(by omega) = v₂ := by simp [hL_eq]
    have hL_N0 : ∀ (i : ℕ) (hi : i < 4), L[3 + i]'(by omega) ∈ S0 := by
      intro i hi
      have heq : L = [u₀, v₁, v₂] ++ (N0 ++ (N1 ++ (N2 ++ ext))) := by simp [hL_eq, List.append_assoc]
      have hget : L[3 + i]'(by omega) = N0[i]'(by omega) := by
        simp only [heq]; rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp; omega)]
        congr 1; simp
      rw [hget]; exact (hN0_mem _).mp (List.getElem_mem _)
    have hL_N1 : ∀ (i : ℕ) (hi : i < 4), L[7 + i]'(by omega) ∈ G.neighborFinset v₁ := by
      intro i hi
      have heq : L = ([u₀, v₁, v₂] ++ N0) ++ (N1 ++ (N2 ++ ext)) := by simp [hL_eq, List.append_assoc]
      have hpre : ([u₀, v₁, v₂] ++ N0).length = 7 := by simp [hN0_len]
      have hget : L[7 + i]'(by omega) = N1[i]'(by omega) := by
        simp only [heq]; rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
        congr 1; omega
      rw [hget]; exact (hN1_mem _).mp (List.getElem_mem _)
    have hL_N2 : ∀ (i : ℕ) (hi : i < 4), L[11 + i]'(by omega) ∈ G.neighborFinset v₂ := by
      intro i hi
      have heq : L = ([u₀, v₁, v₂] ++ N0 ++ N1) ++ (N2 ++ ext) := by simp [hL_eq, List.append_assoc]
      have hpre : ([u₀, v₁, v₂] ++ N0 ++ N1).length = 11 := by simp [hN0_len, hN1_len]
      have hget : L[11 + i]'(by omega) = N2[i]'(by omega) := by
        simp only [heq]; rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
        congr 1; omega
      rw [hget]; exact (hN2_mem _).mp (List.getElem_mem _)
    have hdeg : ∀ i : Fin 17, G.degree (e i) = degOf [(0, 4), (1, 4), (2, 4)] i := by
      intro i; rw [degOf_three_eval]
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceIte]; rw [show i = ⟨0, by decide⟩ from Fin.ext hi0, he_lt 0 (by omega) (by decide), hL_0]; exact hD0_4
      · simp only [hi0, ↓reduceIte]
        by_cases hi1 : i.1 = 1
        · simp only [hi1, ↓reduceIte]; rw [show i = ⟨1, by decide⟩ from Fin.ext hi1, he_lt 1 (by omega) (by decide), hL_1]; exact hv1_deg
        · simp only [hi1, ↓reduceIte]
          by_cases hi2 : i.1 = 2
          · simp only [hi2, ↓reduceIte]; rw [show i = ⟨2, by decide⟩ from Fin.ext hi2, he_lt 2 (by omega) (by decide), hL_2]; exact hv2_deg
          · simp only [hi2, ↓reduceIte]
            have hne : e i ≠ u₀ ∧ e i ≠ v₁ ∧ e i ≠ v₂ :=
              ⟨by rw [← hL_0, ← he_lt 0 (by omega) (by decide)]; exact fun h => hi0 (congrArg Fin.val (e.injective h)),
               by rw [← hL_1, ← he_lt 1 (by omega) (by decide)]; exact fun h => hi1 (congrArg Fin.val (e.injective h)),
               by rw [← hL_2, ← he_lt 2 (by omega) (by decide)]; exact fun h => hi2 (congrArg Fin.val (e.injective h))⟩
            have hge := hG.min_deg (e i)
            by_contra h3
            have hm : e i ∈ highVerts G := mem_highVerts.mpr (by omega)
            rw [hH_v, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h
            · exact hne.1 h
            · exact hne.2.1 h
            · exact hne.2.2 h
    refine false_of_dd16Init e hdeg no4 no8 no16 ?_ ?_ ?_ ?_ (refuted_h3 17 0 4 4 4 sub hsub)
    · intro p hp
      rw [m17EdgesH3_zero_444] at hp
      simp only [List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | hex
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · obtain ⟨h1, h2, _⟩ := hE_extra p hex; exact ⟨by omega, by omega⟩
    · intro p hp; obtain ⟨h1, h2, _⟩ := hN_all p hp; exact ⟨by omega, by omega⟩
    · intro p hp h1 h2
      rw [m17EdgesH3_zero_444] at hp
      simp only [List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | hex
      · rw [he_lt 0 (by omega) h1, he_lt (3 + i) (by omega) h2, hL_0]
        exact (G.mem_neighborFinset _ _).mp (hL_N0 i hi)
      · rw [he_lt 1 (by omega) h1, he_lt (7 + i) (by omega) h2, hL_1]
        exact (G.mem_neighborFinset _ _).mp (hL_N1 i hi)
      · rw [he_lt 2 (by omega) h1, he_lt (11 + i) (by omega) h2, hL_2]
        exact (G.mem_neighborFinset _ _).mp (hL_N2 i hi)
      · obtain ⟨h1', h2', hadj⟩ := hE_extra p hex
        rw [he_lt p.1 h1' h1, he_lt p.2 h2' h2]; exact hadj
    · intro p hp h1 h2
      obtain ⟨h1', h2', hnadj⟩ := hN_all p hp
      rw [he_lt p.1 h1' h1, he_lt p.2 h2' h2]; exact hnadj
  -- Shared nodup proof for [u₀, v₁, v₂] ++ N0 ++ N1 ++ N2
  have mk_base_nd : ∀ (v₁ v₂ : V) (hv12_set : ({v₁, v₂} : Finset V) = {u₁, u₂}) (hv12_ne : v₁ ≠ v₂)
      (N1 N2 : List V), N1.Nodup → N2.Nodup →
      (∀ x, x ∈ N1 ↔ x ∈ G.neighborFinset v₁) → (∀ x, x ∈ N2 ↔ x ∈ G.neighborFinset v₂) →
      ([u₀, v₁, v₂] ++ N0 ++ N1 ++ N2).Nodup := by
    intro v₁ v₂ hv12_set hv12_ne N1 N2 h1nd h2nd h1m h2m
    have hv1H : v₁ ∈ highVerts G := by
      have hm : v₁ ∈ ({u₁, u₂} : Finset V) := by rw [← hv12_set]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl; exact hu₁H; exact hu₂H
    have hv2H : v₂ ∈ highVerts G := by
      have hm : v₂ ∈ ({u₁, u₂} : Finset V) := by rw [← hv12_set]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl; exact hu₁H; exact hu₂H
    have hu0v1 : u₀ ≠ v₁ := by
      have hm : v₁ ∈ ({u₁, u₂} : Finset V) := by rw [← hv12_set]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl; exact hu01; exact hu02
    have hu0v2 : u₀ ≠ v₂ := by
      have hm : v₂ ∈ ({u₁, u₂} : Finset V) := by rw [← hv12_set]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl; exact hu01; exact hu02
    have h01' : Disjoint S0 (G.neighborFinset v₁) := hdisj hu₀H hv1H hu0v1
    have h02' : Disjoint S0 (G.neighborFinset v₂) := hdisj hu₀H hv2H hu0v2
    have h12' : Disjoint (G.neighborFinset v₁) (G.neighborFinset v₂) := hdisj hv1H hv2H hv12_ne
    have hN01 : (N0 ++ N1).Nodup := List.nodup_append.mpr ⟨hN0_nd, h1nd, fun x hx y hy hxy =>
      Finset.disjoint_left.mp h01' ((hN0_mem x).mp hx) ((h1m x).mp (hxy ▸ hy))⟩
    have hN012 : (N0 ++ N1 ++ N2).Nodup := List.nodup_append.mpr ⟨hN01, h2nd, fun x hx y hy hxy => by
      subst hxy
      rcases List.mem_append.mp hx with h | h
      · exact Finset.disjoint_left.mp h02' ((hN0_mem x).mp h) ((h2m x).mp hy)
      · exact Finset.disjoint_left.mp h12' ((h1m x).mp h) ((h2m x).mp hy)⟩
    have hEq : [u₀, v₁, v₂] ++ N0 ++ N1 ++ N2 = [u₀, v₁, v₂] ++ (N0 ++ N1 ++ N2) := by
      simp [List.append_assoc]
    rw [hEq, List.nodup_append]
    refine ⟨by simp [hu0v1, hu0v2, hv12_ne], hN012, fun x hx y hy hxy => ?_⟩
    subst hxy
    have hxH : x ∈ highVerts G := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl; exact hu₀H; exact hv1H; exact hv2H
    have hxL : x ∈ lowVerts G := by
      rcases List.mem_append.mp hy with h01 | h2
      · rcases List.mem_append.mp h01 with h0 | h1
        · exact hG.adj_high_mem_low hu₀H ((G.mem_neighborFinset _ _).mp ((hN0_mem x).mp h0))
        · exact hG.adj_high_mem_low hv1H ((G.mem_neighborFinset _ _).mp ((h1m x).mp h1))
      · exact hG.adj_high_mem_low hv2H ((G.mem_neighborFinset _ _).mp ((h2m x).mp h2))
    exact Finset.disjoint_left.mp disjoint_lowVerts_highVerts hxL hxH
  -- Helper: index lookup in [u₀, v₁, v₂] ++ N0 ++ N1 ++ N2 ++ ext for 0..6
  have getN0 : ∀ (v₁ v₂ : V) (N1 N2 ext : List V) (i : ℕ) (hi : i < 4),
      ([u₀, v₁, v₂] ++ N0 ++ N1 ++ N2 ++ ext)[3 + i]'(by simp [hN0_len]; omega) = N0[i]'(by omega) := by
    intro v₁ v₂ N1 N2 ext i hi
    have heq : [u₀, v₁, v₂] ++ N0 ++ N1 ++ N2 ++ ext = [u₀, v₁, v₂] ++ (N0 ++ (N1 ++ (N2 ++ ext))) := by
      simp [List.append_assoc]
    simp only [heq]
    rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp [hN0_len]; omega)]
    congr 1; simp
  have hH_nadj : ∀ (v₁ v₂ : V), ({v₁, v₂} : Finset V) = {u₁, u₂} →
      ¬G.Adj u₀ v₁ ∧ ¬G.Adj u₀ v₂ ∧ ¬G.Adj v₁ v₂ := by
    intro v₁ v₂ hs
    have h1 : v₁ ∈ highVerts G := by
      have hm : v₁ ∈ ({u₁, u₂} : Finset V) := by rw [← hs]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl; exact hu₁H; exact hu₂H
    have h2 : v₂ ∈ highVerts G := by
      have hm : v₂ ∈ ({u₁, u₂} : Finset V) := by rw [← hs]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl; exact hu₁H; exact hu₂H
    exact ⟨hG.no_high_high_adj hu₀H h1, hG.no_high_high_adj hu₀H h2, hG.no_high_high_adj h1 h2⟩
  have ht0_cases : t0 = 0 ∨ t0 = 1 ∨ t0 = 2 := by omega
  rcases ht0_cases with rfl | rfl | rfl
  · -- t0 = 0 → sub = 1
    let L := [u₀, u₁, u₂] ++ N0 ++ S1.toList ++ S2.toList ++ []
    have hnd : L.Nodup := by
      simpa [L] using mk_base_nd u₁ u₂ rfl hu12 S1.toList S2.toList S1.nodup_toList S2.nodup_toList
        (fun _ => Finset.mem_toList) (fun _ => Finset.mem_toList)
    refine do_sub 1 (by decide) u₁ u₂ rfl hu12 S1.toList S2.toList []
      (by rw [Finset.length_toList, hS1c]) (by rw [Finset.length_toList, hS2c])
      (fun _ => Finset.mem_toList) (fun _ => Finset.mem_toList) L rfl hnd
      (fun _ h => by simp [m17ExtraEdgesH3] at h) (fun p hp => ?_)
    have hna := hH_nadj u₁ u₂ rfl
    simp only [m17NonEdgesH3, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp [L, hN0_len, hS1c, hS2c], by simp [L, hN0_len, hS1c, hS2c], by simpa [L] using hna.1⟩
    · exact ⟨by simp [L, hN0_len, hS1c, hS2c], by simp [L, hN0_len, hS1c, hS2c], by simpa [L] using hna.2.1⟩
    · exact ⟨by simp [L, hN0_len, hS1c, hS2c], by simp [L, hN0_len, hS1c, hS2c], by simpa [L] using hna.2.2⟩
    · refine ⟨by simp [L, hN0_len, hS1c, hS2c], by simp [L, hN0_len, hS1c, hS2c], ?_⟩
      rw [getN0 u₁ u₂ S1.toList S2.toList [] 0 (by decide), getN0 u₁ u₂ S1.toList S2.toList [] 1 (by decide)]
      intro hadj; obtain ⟨k, hk, _⟩ := (hN0_adj 0 1 (by omega) (by omega) (by decide)).mp hadj; omega
    · refine ⟨by simp [L, hN0_len, hS1c, hS2c], by simp [L, hN0_len, hS1c, hS2c], ?_⟩
      rw [getN0 u₁ u₂ S1.toList S2.toList [] 0 (by decide), getN0 u₁ u₂ S1.toList S2.toList [] 2 (by decide)]
      intro hadj; obtain ⟨k, hk, _⟩ := (hN0_adj 0 2 (by omega) (by omega) (by decide)).mp hadj; omega
    · refine ⟨by simp [L, hN0_len, hS1c, hS2c], by simp [L, hN0_len, hS1c, hS2c], ?_⟩
      rw [getN0 u₁ u₂ S1.toList S2.toList [] 0 (by decide), getN0 u₁ u₂ S1.toList S2.toList [] 3 (by decide)]
      intro hadj; obtain ⟨k, hk, _⟩ := (hN0_adj 0 3 (by omega) (by omega) (by decide)).mp hadj; omega
    · refine ⟨by simp [L, hN0_len, hS1c, hS2c], by simp [L, hN0_len, hS1c, hS2c], ?_⟩
      rw [getN0 u₁ u₂ S1.toList S2.toList [] 1 (by decide), getN0 u₁ u₂ S1.toList S2.toList [] 2 (by decide)]
      intro hadj; obtain ⟨k, hk, _⟩ := (hN0_adj 1 2 (by omega) (by omega) (by decide)).mp hadj; omega
    · refine ⟨by simp [L, hN0_len, hS1c, hS2c], by simp [L, hN0_len, hS1c, hS2c], ?_⟩
      rw [getN0 u₁ u₂ S1.toList S2.toList [] 1 (by decide), getN0 u₁ u₂ S1.toList S2.toList [] 3 (by decide)]
      intro hadj; obtain ⟨k, hk, _⟩ := (hN0_adj 1 3 (by omega) (by omega) (by decide)).mp hadj; omega
    · refine ⟨by simp [L, hN0_len, hS1c, hS2c], by simp [L, hN0_len, hS1c, hS2c], ?_⟩
      rw [getN0 u₁ u₂ S1.toList S2.toList [] 2 (by decide), getN0 u₁ u₂ S1.toList S2.toList [] 3 (by decide)]
      intro hadj; obtain ⟨k, hk, _⟩ := (hN0_adj 2 3 (by omega) (by omega) (by decide)).mp hadj; omega
  · -- t0 = 1: N0[0]-N0[1] is the unique edge in S0; pick 3rd neighbour w of N0[0]
    let n₀ := N0[0]'(by omega)
    let n₁ := N0[1]'(by omega)
    have hn0S0 : n₀ ∈ S0 := (hN0_mem n₀).mp (List.getElem_mem _)
    have hn1S0 : n₁ ∈ S0 := (hN0_mem n₁).mp (List.getElem_mem _)
    have hu0n0 : G.Adj u₀ n₀ := (G.mem_neighborFinset _ _).mp hn0S0
    have hn0n1 : G.Adj n₀ n₁ := (hN0_adj 0 1 (by omega) (by omega) (by decide)).mpr ⟨0, by decide, rfl, rfl⟩
    have hdn0 : G.degree n₀ = 3 := mem_lowVerts.mp (hG.adj_high_mem_low hu₀H hu0n0)
    have hu0_ne_n1 : u₀ ≠ n₁ := ((G.mem_neighborFinset _ _).mp hn1S0).ne
    obtain ⟨w, hwu0, hwn1, hn0w⟩ := pick_third_nbr hdn0 hu0_ne_n1 hu0n0.symm hn0n1
    have hw_not_S0 : w ∉ S0 := by
      intro hwS0
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hN0_mem w).mpr hwS0)
      have hj0 : j ≠ 0 := fun h => hn0w.ne (by subst h; rfl)
      have hj1 : j ≠ 1 := fun h => hwn1 (by subst h; rfl)
      obtain ⟨k, hk, _, h2⟩ := (hN0_adj 0 j (by omega) hj (by omega)).mp hn0w
      omega
    have hw_not_H : w ∉ highVerts G := by
      intro hwH
      have hwu0' : w ≠ u₀ := hwu0
      have hz2 := hcommon_L2 hu₀H hwH hwu0'.symm hu0n0 hn0w.symm
      rw [hL2_empty] at hz2; exact Finset.notMem_empty n₀ hz2
    -- Shared non-edge checker for t0 = 1
    have mk_nonE_t1 : ∀ (v₁ v₂ : V) (hs : ({v₁, v₂} : Finset V) = {u₁, u₂})
        (N1 N2 ext : List V) (h1l : N1.length = 4) (h2l : N2.length = 4)
        (sub : ℕ) (_hsub : sub = 2 ∨ sub = 3),
        let L := [u₀, v₁, v₂] ++ N0 ++ N1 ++ N2 ++ ext
        ∀ p ∈ m17NonEdgesH3 sub, ∃ (h1 : p.1 < L.length) (h2 : p.2 < L.length), ¬G.Adj L[p.1] L[p.2] := by
      intro v₁ v₂ hs N1 N2 ext h1l h2l sub hsub L p hp
      have hna := hH_nadj v₁ v₂ hs
      have hnon : m17NonEdgesH3 sub = [(0, 1), (0, 2), (1, 2), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)] := by
        rcases hsub with rfl | rfl <;> rfl
      rw [hnon] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      have hLlen15 : 15 ≤ L.length := by simp [L, hN0_len, h1l, h2l]; omega
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by omega, by omega, by simpa [L] using hna.1⟩
      · exact ⟨by omega, by omega, by simpa [L] using hna.2.1⟩
      · exact ⟨by omega, by omega, by simpa [L] using hna.2.2⟩
      · refine ⟨by omega, by omega, ?_⟩
        rw [getN0 v₁ v₂ N1 N2 ext 0 (by decide), getN0 v₁ v₂ N1 N2 ext 2 (by decide)]
        intro hadj; obtain ⟨k, hk, _, h2⟩ := (hN0_adj 0 2 (by omega) (by omega) (by decide)).mp hadj; omega
      · refine ⟨by omega, by omega, ?_⟩
        rw [getN0 v₁ v₂ N1 N2 ext 0 (by decide), getN0 v₁ v₂ N1 N2 ext 3 (by decide)]
        intro hadj; obtain ⟨k, hk, _, h2⟩ := (hN0_adj 0 3 (by omega) (by omega) (by decide)).mp hadj; omega
      · refine ⟨by omega, by omega, ?_⟩
        rw [getN0 v₁ v₂ N1 N2 ext 1 (by decide), getN0 v₁ v₂ N1 N2 ext 2 (by decide)]
        intro hadj; obtain ⟨k, hk, h1, _⟩ := (hN0_adj 1 2 (by omega) (by omega) (by decide)).mp hadj; omega
      · refine ⟨by omega, by omega, ?_⟩
        rw [getN0 v₁ v₂ N1 N2 ext 1 (by decide), getN0 v₁ v₂ N1 N2 ext 3 (by decide)]
        intro hadj; obtain ⟨k, hk, h1, _⟩ := (hN0_adj 1 3 (by omega) (by omega) (by decide)).mp hadj; omega
      · refine ⟨by omega, by omega, ?_⟩
        rw [getN0 v₁ v₂ N1 N2 ext 2 (by decide), getN0 v₁ v₂ N1 N2 ext 3 (by decide)]
        intro hadj; obtain ⟨k, hk, h1, _⟩ := (hN0_adj 2 3 (by omega) (by omega) (by decide)).mp hadj; omega
    by_cases hw1 : w ∈ S1
    · let N1 := w :: (S1.erase w).toList
      have hN1_len : N1.length = 4 := by
        simp only [N1, List.length_cons, Finset.length_toList, Finset.card_erase_of_mem hw1, hS1c]
      have hN1_nd : N1.Nodup := List.nodup_cons.mpr
        ⟨fun h => (Finset.notMem_erase w S1) (Finset.mem_toList.mp h), (S1.erase w).nodup_toList⟩
      have hN1_mem : ∀ x, x ∈ N1 ↔ x ∈ S1 := fun x => by
        simp only [N1, List.mem_cons, Finset.mem_toList, Finset.mem_erase]
        exact ⟨fun h => by rcases h with rfl | ⟨_, hx⟩; exact hw1; exact hx,
          fun hx => by by_cases h : x = w; exact Or.inl h; exact Or.inr ⟨h, hx⟩⟩
      let L := [u₀, u₁, u₂] ++ N0 ++ N1 ++ S2.toList ++ []
      have hnd : L.Nodup := by
        simpa [L] using mk_base_nd u₁ u₂ rfl hu12 N1 S2.toList hN1_nd S2.nodup_toList hN1_mem
          (fun _ => Finset.mem_toList)
      refine do_sub 2 (by decide) u₁ u₂ rfl hu12 N1 S2.toList [] hN1_len
        (by rw [Finset.length_toList, hS2c]) hN1_mem (fun _ => Finset.mem_toList) L rfl hnd ?_
        (mk_nonE_t1 u₁ u₂ rfl N1 S2.toList [] hN1_len (by rw [Finset.length_toList, hS2c]) 2 (Or.inl rfl))
      intro p hp; simp only [m17ExtraEdgesH3, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · refine ⟨by simp [L, hN0_len, hN1_len, hS2c], by simp [L, hN0_len, hN1_len, hS2c], ?_⟩
        rw [getN0 u₁ u₂ N1 S2.toList [] 0 (by decide), getN0 u₁ u₂ N1 S2.toList [] 1 (by decide)]
        exact hn0n1
      · refine ⟨by simp [L, hN0_len, hN1_len, hS2c], by simp [L, hN0_len, hN1_len, hS2c], ?_⟩
        rw [getN0 u₁ u₂ N1 S2.toList [] 0 (by decide)]
        have hL7 : L[7]'(by simp [L, hN0_len, hN1_len, hS2c]) = w := by
          have heq : L = ([u₀, u₁, u₂] ++ N0) ++ (N1 ++ S2.toList) := by simp [L, List.append_assoc]
          have hpre : ([u₀, u₁, u₂] ++ N0).length = 7 := by simp [hN0_len]
          simp only [heq]
          rw [List.getElem_append_right (by omega), List.getElem_append_left (by rw [hpre]; simp [hN1_len])]
          simp only [hpre, Nat.sub_self]; rfl
        rw [hL7]; exact hn0w
    · by_cases hw2 : w ∈ S2
      · let N1 := w :: (S2.erase w).toList
        have hN1_len : N1.length = 4 := by
          simp only [N1, List.length_cons, Finset.length_toList, Finset.card_erase_of_mem hw2, hS2c]
        have hN1_nd : N1.Nodup := List.nodup_cons.mpr
          ⟨fun h => (Finset.notMem_erase w S2) (Finset.mem_toList.mp h), (S2.erase w).nodup_toList⟩
        have hN1_mem : ∀ x, x ∈ N1 ↔ x ∈ S2 := fun x => by
          simp only [N1, List.mem_cons, Finset.mem_toList, Finset.mem_erase]
          exact ⟨fun h => by rcases h with rfl | ⟨_, hx⟩; exact hw2; exact hx,
            fun hx => by by_cases h : x = w; exact Or.inl h; exact Or.inr ⟨h, hx⟩⟩
        let L := [u₀, u₂, u₁] ++ N0 ++ N1 ++ S1.toList ++ []
        have hset21 : ({u₂, u₁} : Finset V) = {u₁, u₂} := Finset.pair_comm u₂ u₁
        have hnd : L.Nodup := by
          simpa [L] using mk_base_nd u₂ u₁ hset21 hu12.symm N1 S1.toList hN1_nd S1.nodup_toList
            hN1_mem (fun _ => Finset.mem_toList)
        refine do_sub 2 (by decide) u₂ u₁ hset21 hu12.symm N1 S1.toList [] hN1_len
          (by rw [Finset.length_toList, hS1c]) hN1_mem (fun _ => Finset.mem_toList) L rfl hnd ?_
          (mk_nonE_t1 u₂ u₁ hset21 N1 S1.toList [] hN1_len (by rw [Finset.length_toList, hS1c]) 2 (Or.inl rfl))
        intro p hp; simp only [m17ExtraEdgesH3, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · refine ⟨by simp [L, hN0_len, hN1_len, hS1c], by simp [L, hN0_len, hN1_len, hS1c], ?_⟩
          rw [getN0 u₂ u₁ N1 S1.toList [] 0 (by decide), getN0 u₂ u₁ N1 S1.toList [] 1 (by decide)]
          exact hn0n1
        · refine ⟨by simp [L, hN0_len, hN1_len, hS1c], by simp [L, hN0_len, hN1_len, hS1c], ?_⟩
          rw [getN0 u₂ u₁ N1 S1.toList [] 0 (by decide)]
          have hL7 : L[7]'(by simp [L, hN0_len, hN1_len, hS1c]) = w := by
            have heq : L = ([u₀, u₂, u₁] ++ N0) ++ (N1 ++ S1.toList) := by simp [L, List.append_assoc]
            have hpre : ([u₀, u₂, u₁] ++ N0).length = 7 := by simp [hN0_len]
            simp only [heq]
            rw [List.getElem_append_right (by omega), List.getElem_append_left (by rw [hpre]; simp [hN1_len])]
            simp only [hpre, Nat.sub_self]; rfl
          rw [hL7]; exact hn0w
      · -- w is outside [u₀, u₁, u₂] ++ N0 ++ S1 ++ S2 → place w at index 15 (sub = 3)
        let L := [u₀, u₁, u₂] ++ N0 ++ S1.toList ++ S2.toList ++ [w]
        have hbase_nd := mk_base_nd u₁ u₂ rfl hu12 S1.toList S2.toList S1.nodup_toList S2.nodup_toList
          (fun _ => Finset.mem_toList) (fun _ => Finset.mem_toList)
        have hnd : L.Nodup := List.nodup_append.mpr ⟨hbase_nd, List.nodup_singleton w, fun x hx y hy hxy => by
          rw [List.mem_singleton] at hy; subst hy; subst hxy
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with (((rfl | rfl | rfl) | h0) | h1) | h2
          · exact hw_not_H hu₀H
          · exact hw_not_H hu₁H
          · exact hw_not_H hu₂H
          · exact hw_not_S0 ((hN0_mem _).mp h0)
          · exact hw1 (Finset.mem_toList.mp h1)
          · exact hw2 (Finset.mem_toList.mp h2)⟩
        refine do_sub 3 (by decide) u₁ u₂ rfl hu12 S1.toList S2.toList [w]
          (by rw [Finset.length_toList, hS1c]) (by rw [Finset.length_toList, hS2c])
          (fun _ => Finset.mem_toList) (fun _ => Finset.mem_toList) L rfl hnd ?_
          (mk_nonE_t1 u₁ u₂ rfl S1.toList S2.toList [w] (by rw [Finset.length_toList, hS1c])
            (by rw [Finset.length_toList, hS2c]) 3 (Or.inr rfl))
        intro p hp; simp only [m17ExtraEdgesH3, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · refine ⟨by simp [L, hN0_len, hS1c, hS2c], by simp [L, hN0_len, hS1c, hS2c], ?_⟩
          rw [getN0 u₁ u₂ S1.toList S2.toList [w] 0 (by decide), getN0 u₁ u₂ S1.toList S2.toList [w] 1 (by decide)]
          exact hn0n1
        · refine ⟨by simp [L, hN0_len, hS1c, hS2c], by simp [L, hN0_len, hS1c, hS2c], ?_⟩
          rw [getN0 u₁ u₂ S1.toList S2.toList [w] 0 (by decide)]
          have hL15 : L[15]'(by simp [L, hN0_len, hS1c, hS2c]) = w := by
            have hpre : ([u₀, u₁, u₂] ++ N0 ++ S1.toList ++ S2.toList).length = 15 := by
              simp [hN0_len, hS1c, hS2c]
            dsimp only [L]; rw [List.getElem_append_right (by omega)]; simp only [hpre, Nat.sub_self]; rfl
          rw [hL15]; exact hn0w
  · -- t0 = 2 → sub = 4
    let L := [u₀, u₁, u₂] ++ N0 ++ S1.toList ++ S2.toList ++ []
    have hnd : L.Nodup := by
      simpa [L] using mk_base_nd u₁ u₂ rfl hu12 S1.toList S2.toList S1.nodup_toList S2.nodup_toList
        (fun _ => Finset.mem_toList) (fun _ => Finset.mem_toList)
    refine do_sub 4 (by decide) u₁ u₂ rfl hu12 S1.toList S2.toList []
      (by rw [Finset.length_toList, hS1c]) (by rw [Finset.length_toList, hS2c])
      (fun _ => Finset.mem_toList) (fun _ => Finset.mem_toList) L rfl hnd ?_ ?_
    · intro p hp; simp only [m17ExtraEdgesH3, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · refine ⟨by simp [L, hN0_len, hS1c, hS2c], by simp [L, hN0_len, hS1c, hS2c], ?_⟩
        rw [getN0 u₁ u₂ S1.toList S2.toList [] 0 (by decide), getN0 u₁ u₂ S1.toList S2.toList [] 1 (by decide)]
        exact (hN0_adj 0 1 (by omega) (by omega) (by decide)).mpr ⟨0, by decide, rfl, rfl⟩
      · refine ⟨by simp [L, hN0_len, hS1c, hS2c], by simp [L, hN0_len, hS1c, hS2c], ?_⟩
        rw [getN0 u₁ u₂ S1.toList S2.toList [] 2 (by decide), getN0 u₁ u₂ S1.toList S2.toList [] 3 (by decide)]
        exact (hN0_adj 2 3 (by omega) (by omega) (by decide)).mpr ⟨1, by decide, rfl, rfl⟩
    · intro p hp
      have hna := hH_nadj u₁ u₂ rfl
      simp only [m17NonEdgesH3, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by simp [L, hN0_len, hS1c, hS2c], by simp [L, hN0_len, hS1c, hS2c], by simpa [L] using hna.1⟩
      · exact ⟨by simp [L, hN0_len, hS1c, hS2c], by simp [L, hN0_len, hS1c, hS2c], by simpa [L] using hna.2.1⟩
      · exact ⟨by simp [L, hN0_len, hS1c, hS2c], by simp [L, hN0_len, hS1c, hS2c], by simpa [L] using hna.2.2⟩
      · refine ⟨by simp [L, hN0_len, hS1c, hS2c], by simp [L, hN0_len, hS1c, hS2c], ?_⟩
        rw [getN0 u₁ u₂ S1.toList S2.toList [] 0 (by decide), getN0 u₁ u₂ S1.toList S2.toList [] 2 (by decide)]
        intro hadj; obtain ⟨k, hk, h1, h2⟩ := (hN0_adj 0 2 (by omega) (by omega) (by decide)).mp hadj; omega
      · refine ⟨by simp [L, hN0_len, hS1c, hS2c], by simp [L, hN0_len, hS1c, hS2c], ?_⟩
        rw [getN0 u₁ u₂ S1.toList S2.toList [] 0 (by decide), getN0 u₁ u₂ S1.toList S2.toList [] 3 (by decide)]
        intro hadj; obtain ⟨k, hk, h1, h2⟩ := (hN0_adj 0 3 (by omega) (by omega) (by decide)).mp hadj; omega
      · refine ⟨by simp [L, hN0_len, hS1c, hS2c], by simp [L, hN0_len, hS1c, hS2c], ?_⟩
        rw [getN0 u₁ u₂ S1.toList S2.toList [] 1 (by decide), getN0 u₁ u₂ S1.toList S2.toList [] 2 (by decide)]
        intro hadj; obtain ⟨k, hk, h1, h2⟩ := (hN0_adj 1 2 (by omega) (by omega) (by decide)).mp hadj; omega
      · refine ⟨by simp [L, hN0_len, hS1c, hS2c], by simp [L, hN0_len, hS1c, hS2c], ?_⟩
        rw [getN0 u₁ u₂ S1.toList S2.toList [] 1 (by decide), getN0 u₁ u₂ S1.toList S2.toList [] 3 (by decide)]
        intro hadj; obtain ⟨k, hk, h1, h2⟩ := (hN0_adj 1 3 (by omega) (by omega) (by decide)).mp hadj; omega

private theorem mem_specsH3_of_conds {n eM D0 D1 D2 : ℕ}
    (hn : n = 16 ∨ n = 17) (heM : eM ≤ 3)
    (hD0_ge : 4 ≤ D0) (hD1_ge : 4 ≤ D1) (hD2_ge : 4 ≤ D2)
    (hD0_bd : 1 + 2 * D0 ≤ n) (hD1_bd : 1 + 2 * D1 ≤ n) (hD2_bd : 1 + 2 * D2 ≤ n)
    (hD0_odd : Odd D0 → 2 + 2 * D0 ≤ n) (hD1_odd : Odd D1 → 2 + 2 * D1 ≤ n)
    (hD2_odd : Odd D2 → 2 + 2 * D2 ≤ n)
    (hsum : D0 + D1 + D2 ≤ n - 3 + eM) (hev : (3 * (n - 3) + D0 + D1 + D2) % 2 = 0)
    (hs0 : eM = 0 → D1 ≤ D0 ∧ D2 ≤ D1) (hs1 : eM = 1 → D1 ≤ D0)
    (hs2 : eM = 2 → D2 ≤ D1) (hs3 : eM = 3 → D1 ≤ D0 ∧ D2 ≤ D1)
    (hne : ¬(n = 17 ∧ eM = 0 ∧ D0 = 4 ∧ D1 = 4 ∧ D2 = 4)) :
    (n, eM, D0, D1, D2, 0) ∈ specsH3 := by
  have hall := checkSpecsH3_eq_true
  simp only [checkSpecsH3, List.all_eq_true] at hall
  have hn_m : n ∈ ([16, 17] : List ℕ) := by rcases hn with rfl | rfl <;> simp
  have heM_m : eM ∈ ([0, 1, 2, 3] : List ℕ) := by
    rcases (show eM = 0 ∨ eM = 1 ∨ eM = 2 ∨ eM = 3 by omega) with rfl | rfl | rfl | rfl <;> simp
  have hD0_m : D0 ∈ ([4, 5, 6, 7, 8] : List ℕ) := by
    rcases (show D0 = 4 ∨ D0 = 5 ∨ D0 = 6 ∨ D0 = 7 ∨ D0 = 8 by omega) with rfl | rfl | rfl | rfl | rfl <;> simp
  have hD1_m : D1 ∈ ([4, 5, 6, 7, 8] : List ℕ) := by
    rcases (show D1 = 4 ∨ D1 = 5 ∨ D1 = 6 ∨ D1 = 7 ∨ D1 = 8 by omega) with rfl | rfl | rfl | rfl | rfl <;> simp
  have hD2_m : D2 ∈ ([4, 5, 6, 7, 8] : List ℕ) := by
    rcases (show D2 = 4 ∨ D2 = 5 ∨ D2 = 6 ∨ D2 = 7 ∨ D2 = 8 by omega) with rfl | rfl | rfl | rfl | rfl <;> simp
  have h := hall n hn_m eM heM_m D0 hD0_m D1 hD1_m D2 hD2_m
  have ho0 : (D0 % 2 == 0 || decide (2 + 2 * D0 ≤ n)) = true := by
    by_cases ho : D0 % 2 = 0
    · simp [ho]
    · simp [hD0_odd ⟨D0 / 2, by omega⟩]
  have ho1 : (D1 % 2 == 0 || decide (2 + 2 * D1 ≤ n)) = true := by
    by_cases ho : D1 % 2 = 0
    · simp [ho]
    · simp [hD1_odd ⟨D1 / 2, by omega⟩]
  have ho2 : (D2 % 2 == 0 || decide (2 + 2 * D2 ≤ n)) = true := by
    by_cases ho : D2 % 2 = 0
    · simp [ho]
    · simp [hD2_odd ⟨D2 / 2, by omega⟩]
  have h0B : (eM != 0 || (decide (D1 ≤ D0) && decide (D2 ≤ D1))) = true := by
    by_cases he : eM = 0
    · obtain ⟨a, b⟩ := hs0 he; simp [he, a, b]
    · simp [he]
  have h1B : (eM != 1 || decide (D1 ≤ D0)) = true := by
    by_cases he : eM = 1
    · simp [he, hs1 he]
    · simp [he]
  have h2B : (eM != 2 || decide (D2 ≤ D1)) = true := by
    by_cases he : eM = 2
    · simp [he, hs2 he]
    · simp [he]
  have h3B : (eM != 3 || (decide (D1 ≤ D0) && decide (D2 ≤ D1))) = true := by
    by_cases he : eM = 3
    · obtain ⟨a, b⟩ := hs3 he; simp [he, a, b]
    · simp [he]
  have hneB : (!(n == 17 && eM == 0 && D0 == 4 && D1 == 4 && D2 == 4)) = true := by
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    by_contra hc; push Not at hc
    exact hne ⟨hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩
  simp only [hD0_bd, hD1_bd, hD2_bd, ho0, ho1, ho2, hsum, hev, h0B, h1B, h2B, h3B, hneB,
    decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.contains_iff_mem] at h
  exact h

theorem false_of_h3 {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    (h1617 : Fintype.card V = 16 ∨ Fintype.card V = 17)
    (hh : #(highVerts G) = 3) : False := by
  have no4 : ¬HasCycleOfLength G 4 := fun h => hG.no_dyadic h.hasDyadicCycle_of_four
  have no8 : ¬HasCycleOfLength G 8 := fun h => hG.no_dyadic h.hasDyadicCycle_of_eight
  have no16 : ¬HasCycleOfLength G 16 := fun h => hG.no_dyadic ⟨4, by simpa using h⟩
  obtain ⟨eM, u₀, u₁, u₂, heM3, hu01, hu02, hu12, hH012, hcardL2, hs0, hs1, hs2, hs3, hMadj⟩ :=
    m17_exists_h3_canon hG hh
  have hu₀H : u₀ ∈ highVerts G := by rw [hH012]; simp
  have hu₁H : u₁ ∈ highVerts G := by rw [hH012]; simp
  have hu₂H : u₂ ∈ highVerts G := by rw [hH012]; simp
  obtain ⟨hM01, hM02, hM12⟩ := hMadj hu₀H hu₁H hu₂H
  set D0 := G.degree u₀ with hD0_def
  set D1 := G.degree u₁ with hD1_def
  set D2 := G.degree u₂ with hD2_def
  have hD0_ge : 4 ≤ D0 := mem_highVerts.mp hu₀H
  have hD1_ge : 4 ≤ D1 := mem_highVerts.mp hu₁H
  have hD2_ge : 4 ≤ D2 := mem_highVerts.mp hu₂H
  have hD0_bd : 1 + 2 * D0 ≤ Fintype.card V := one_add_two_mul_degree_le hG.min_deg no4 u₀
  have hD1_bd : 1 + 2 * D1 ≤ Fintype.card V := one_add_two_mul_degree_le hG.min_deg no4 u₁
  have hD2_bd : 1 + 2 * D2 ≤ Fintype.card V := one_add_two_mul_degree_le hG.min_deg no4 u₂
  have hD0_odd : Odd D0 → 2 + 2 * D0 ≤ Fintype.card V := two_add_two_mul_degree_le_of_odd hG.min_deg no4
  have hD1_odd : Odd D1 → 2 + 2 * D1 ≤ Fintype.card V := two_add_two_mul_degree_le_of_odd hG.min_deg no4
  have hD2_odd : Odd D2 → 2 + 2 * D2 ≤ Fintype.card V := two_add_two_mul_degree_le_of_odd hG.min_deg no4
  have hsumH : ∑ u ∈ highVerts G, G.degree u = D0 + D1 + D2 := by
    rw [hH012, Finset.sum_insert (by simp [hu01, hu02]), Finset.sum_pair hu12]; omega
  have hsum_le := m17_sum_degrees_high_le hG
  rw [hsumH, hh, hcardL2] at hsum_le
  have hev := m17_handshaking_high_low hG.min_deg
  rw [hsumH, hh] at hev
  obtain ⟨m_ev, hm_ev⟩ := hev
  have hlow_other : ∀ v : V, v ≠ u₀ → v ≠ u₁ → v ≠ u₂ → G.degree v = 3 := fun v h0 h1 h2 => by
    have hge := hG.min_deg v
    by_contra h3
    have hvH : v ∈ highVerts G := mem_highVerts.mpr (by omega)
    rw [hH012, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hvH
    rcases hvH with rfl | rfl | rfl <;> contradiction
  have hcommon_L2 : ∀ {x y z : V}, x ∈ highVerts G → y ∈ highVerts G → x ≠ y →
      G.Adj x z → G.Adj y z → z ∈ lowVertsOf G 2 := by
    intro x y z hx hy hxy hxz hyz
    have hzL : z ∈ lowVerts G := hG.adj_high_mem_low hx hxz
    refine mem_lowVertsOf.mpr ⟨mem_lowVerts.mp hzL, ?_⟩
    have hge2 : 2 ≤ #(Finset.univ.filter fun u => G.Adj z u ∧ 4 ≤ G.degree u) := by
      have hsub : ({x, y} : Finset V) ⊆ Finset.univ.filter fun u => G.Adj z u ∧ 4 ≤ G.degree u := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz.symm, mem_highVerts.mp hx⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz.symm, mem_highVerts.mp hy⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair hxy] at this; exact this
    have hle2 := hG.card_high_nbrs_le_two_of_low hzL
    omega
  by_cases hspec17 : Fintype.card V = 17 ∧ eM = 0 ∧ D0 = 4 ∧ D1 = 4 ∧ D2 = 4
  · exact false_of_h3_17_0_444 hG hspec17.1 u₀ u₁ u₂ hu01 hu02 hu12 hH012
      (hcardL2.trans hspec17.2.1) hspec17.2.2.1 hspec17.2.2.2.1 hspec17.2.2.2.2
  · -- Standard sub = 0 case (all other h = 3 tuples)
    let uAt (i : ℕ) : V := match i with | 0 => u₀ | 1 => u₁ | _ => u₂
    have hdM_ex : ∃ dM0 dM1 dM2 : ℕ,
        dM0 = (if 1 ≤ eM then 1 else 0) + (if 2 ≤ eM then 1 else 0) ∧
        dM1 = (if 1 ≤ eM then 1 else 0) + (if 3 ≤ eM then 1 else 0) ∧
        dM2 = (if 2 ≤ eM then 1 else 0) + (if 3 ≤ eM then 1 else 0) ∧
        dM0 ≤ 2 ∧ dM1 ≤ 2 ∧ dM2 ≤ 2 ∧ dM0 + dM1 + dM2 = 2 * eM :=
      ⟨_, _, _, rfl, rfl, rfl, by split_ifs <;> omega, by split_ifs <;> omega,
        by split_ifs <;> omega, by split_ifs <;> omega⟩
    obtain ⟨dM0, dM1, dM2, hdM0, hdM1, hdM2, hdM0_le, hdM1_le, hdM2_le, hdM_sum⟩ := hdM_ex
    have heM_mem : eM ∈ ([0, 1, 2, 3] : List ℕ) := by
      rcases (show eM = 0 ∨ eM = 1 ∨ eM = 2 ∨ eM = 3 by omega) with rfl | rfl | rfl | rfl <;> simp
    have hexL2 : ∀ (p : ℕ × ℕ), p ∈ ddMEdgesH3 eM →
        ∃ v ∈ lowVertsOf G 2, G.Adj v (uAt p.1) ∧ G.Adj v (uAt p.2) := by
      intro p hp
      rcases m17_ddMEdgesH3_mem_iff eM heM_mem p hp with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
      · exact (hM01.mpr h).2
      · exact (hM02.mpr h).2
      · exact (hM12.mpr h).2
    choose l2of hl2mem hl2a hl2b using hexL2
    let L2 : List V := (ddMEdgesH3 eM).attach.map fun ⟨p, hp⟩ => l2of p hp
    have hL2_len : L2.length = eM := by
      dsimp only [L2]; rw [List.length_map, List.length_attach, m17_ddMEdgesH3_len eM heM_mem]
    have huAt_inj : ∀ {i j : ℕ}, i < 3 → j < 3 → uAt i = uAt j → i = j := by
      intro i j hi hj h
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
        dsimp only [uAt] at h
      · rfl
      · exact (hu01 h).elim
      · exact (hu02 h).elim
      · exact (hu01 h.symm).elim
      · rfl
      · exact (hu12 h).elim
      · exact (hu02 h.symm).elim
      · exact (hu12 h.symm).elim
      · rfl
    have huAtH : ∀ i < 3, uAt i ∈ highVerts G := by
      intro i hi; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> assumption
    have hl2_inj : ∀ {p q : ℕ × ℕ} (hp : p ∈ ddMEdgesH3 eM) (hq : q ∈ ddMEdgesH3 eM),
        l2of p hp = l2of q hq → p = q := by
      intro p q hp hq heq
      have hpe := m17_ddMEdgesH3_bounds eM heM_mem p hp
      have hqe := m17_ddMEdgesH3_bounds eM heM_mem q hq
      have hsetp := highNbrs_eq_pair (hl2mem p hp) (huAtH p.1 hpe.1) (huAtH p.2 hpe.2.1)
        (fun h => by have := huAt_inj hpe.1 hpe.2.1 h; omega) (hl2a p hp) (hl2b p hp)
      have hsetq := highNbrs_eq_pair (hl2mem q hq) (huAtH q.1 hqe.1) (huAtH q.2 hqe.2.1)
        (fun h => by have := huAt_inj hqe.1 hqe.2.1 h; omega) (hl2a q hq) (hl2b q hq)
      rw [heq] at hsetp
      have hpair : ({uAt p.1, uAt p.2} : Finset V) = {uAt q.1, uAt q.2} := hsetp.symm.trans hsetq
      have h1 : uAt p.1 ∈ ({uAt q.1, uAt q.2} : Finset V) := by rw [← hpair]; simp
      have h2 : uAt p.2 ∈ ({uAt q.1, uAt q.2} : Finset V) := by rw [← hpair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · have := huAt_inj hpe.1 hqe.1 h1; have := huAt_inj hpe.2.1 hqe.1 h2; omega
      · have e1 := huAt_inj hpe.1 hqe.1 h1; have e2 := huAt_inj hpe.2.1 hqe.2.1 h2; ext <;> omega
      · have := huAt_inj hpe.1 hqe.2.1 h1; have := huAt_inj hpe.2.1 hqe.1 h2; omega
      · have := huAt_inj hpe.1 hqe.2.1 h1; have := huAt_inj hpe.2.1 hqe.2.1 h2; omega
    have hL2_nd : L2.Nodup :=
      List.Nodup.map (fun ⟨p, hp⟩ ⟨q, hq⟩ heq => Subtype.ext (hl2_inj hp hq heq))
        (List.Nodup.attach (m17_ddMEdgesH3_nodup eM heM_mem))
    have hL2_toFinset : L2.toFinset = lowVertsOf G 2 :=
      Finset.eq_of_subset_of_card_le
        (fun v hv => by
          obtain ⟨⟨p, hp⟩, -, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv); exact hl2mem p hp)
        (by rw [List.toFinset_card_of_nodup hL2_nd, hL2_len, hcardL2])
    let S0 : Finset V := G.neighborFinset u₀ \ lowVertsOf G 2
    let S1 : Finset V := G.neighborFinset u₁ \ lowVertsOf G 2
    let S2 : Finset V := G.neighborFinset u₂ \ lowVertsOf G 2
    have hinter_L2 : ∀ (i : ℕ) (hi : i < 3),
        #(G.neighborFinset (uAt i) ∩ lowVertsOf G 2) =
          if i = 0 then dM0 else if i = 1 then dM1 else dM2 := by
      intro i hi
      have hsub : G.neighborFinset (uAt i) ∩ lowVertsOf G 2 =
          (((ddMEdgesH3 eM).attach.filter fun ⟨p, _⟩ => p.1 = i ∨ p.2 = i).map
            fun ⟨p, hp⟩ => l2of p hp).toFinset := by
        ext v
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset,
          List.mem_map, List.mem_filter, List.mem_attach, true_and, decide_eq_true_eq]
        constructor
        · rintro ⟨huv, hv2⟩
          obtain ⟨⟨p, hp⟩, -, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hL2_toFinset.symm ▸ hv2))
          refine ⟨⟨p, hp⟩, ?_, rfl⟩
          have hpe := m17_ddMEdgesH3_bounds eM heM_mem p hp
          have hsetp := highNbrs_eq_pair (hl2mem p hp) (huAtH p.1 hpe.1) (huAtH p.2 hpe.2.1)
            (fun h => by have := huAt_inj hpe.1 hpe.2.1 h; omega) (hl2a p hp) (hl2b p hp)
          have hui : uAt i ∈ ({uAt p.1, uAt p.2} : Finset V) := by
            rw [← hsetp]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm, mem_highVerts.mp (huAtH i hi)⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hui
          rcases hui with h | h
          · exact Or.inl (huAt_inj hi hpe.1 h).symm
          · exact Or.inr (huAt_inj hi hpe.2.1 h).symm
        · rintro ⟨⟨p, hp⟩, hpi | hpi, rfl⟩
          · exact ⟨hpi ▸ (hl2a p hp).symm, hl2mem p hp⟩
          · exact ⟨hpi ▸ (hl2b p hp).symm, hl2mem p hp⟩
      rw [hsub]
      have hnd : (((ddMEdgesH3 eM).attach.filter fun ⟨p, _⟩ => p.1 = i ∨ p.2 = i).map
          fun ⟨p, hp⟩ => l2of p hp).Nodup :=
        List.Nodup.map (fun ⟨p, hp⟩ ⟨q, hq⟩ heq => Subtype.ext (hl2_inj hp hq heq))
          ((List.Nodup.attach (m17_ddMEdgesH3_nodup eM heM_mem)).filter _)
      rw [List.toFinset_card_of_nodup hnd, List.length_map]
      have hlen_eq : ∀ (l : List (ℕ × ℕ)) (f : ℕ × ℕ → Bool),
          (l.attach.filter fun x => f x.1).length = (l.filter f).length := by
        intro l f; induction l with
        | nil => rfl
        | cons hd tl ih =>
          simp only [List.attach_cons, List.filter_cons]
          split_ifs <;> simp [List.filter_map, Function.comp_def, ← ih]
      rw [hlen_eq (ddMEdgesH3 eM) (fun p => decide (p.1 = i ∨ p.2 = i))]
      have hi_m : i ∈ ([0, 1, 2] : List ℕ) := by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simp
      have hcnt := m17_ddMEdgesH3_deg_count eM heM_mem i hi_m
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
        simpa [hdM0, hdM1, hdM2] using hcnt
    have hS0card : #S0 = D0 - dM0 := by
      have := Finset.card_sdiff_add_card_inter (G.neighborFinset u₀) (lowVertsOf G 2)
      have h0 : #(G.neighborFinset u₀ ∩ lowVertsOf G 2) = dM0 := hinter_L2 0 (by omega)
      rw [G.card_neighborFinset_eq_degree, h0] at this; change #S0 + dM0 = D0 at this; omega
    have hS1card : #S1 = D1 - dM1 := by
      have := Finset.card_sdiff_add_card_inter (G.neighborFinset u₁) (lowVertsOf G 2)
      have h1 : #(G.neighborFinset u₁ ∩ lowVertsOf G 2) = dM1 := hinter_L2 1 (by omega)
      rw [G.card_neighborFinset_eq_degree, h1] at this; change #S1 + dM1 = D1 at this; omega
    have hS2card : #S2 = D2 - dM2 := by
      have := Finset.card_sdiff_add_card_inter (G.neighborFinset u₂) (lowVertsOf G 2)
      have h2 : #(G.neighborFinset u₂ ∩ lowVertsOf G 2) = dM2 := hinter_L2 2 (by omega)
      rw [G.card_neighborFinset_eq_degree, h2] at this; change #S2 + dM2 = D2 at this; omega
    have hdisj01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun z hz0 hz1 =>
      (Finset.mem_sdiff.mp hz0).2 (hcommon_L2 hu₀H hu₁H hu01
        ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hz0).1)
        ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hz1).1))
    have hdisj02 : Disjoint S0 S2 := Finset.disjoint_left.mpr fun z hz0 hz2 =>
      (Finset.mem_sdiff.mp hz0).2 (hcommon_L2 hu₀H hu₂H hu02
        ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hz0).1)
        ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hz2).1))
    have hdisj12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun z hz1 hz2 =>
      (Finset.mem_sdiff.mp hz1).2 (hcommon_L2 hu₁H hu₂H hu12
        ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hz1).1)
        ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hz2).1))
    let L : List V := [u₀, u₁, u₂] ++ L2 ++ S0.toList ++ S1.toList ++ S2.toList
    have hL_len : L.length = 3 + eM + (D0 - dM0) + (D1 - dM1) + (D2 - dM2) := by
      simp only [L, List.length_append, List.length_cons, List.length_nil, hL2_len,
        Finset.length_toList, hS0card, hS1card, hS2card]
    have hL_nd : L.Nodup := by
      have hS01 : (S0.toList ++ S1.toList).Nodup := List.nodup_append.mpr
        ⟨S0.nodup_toList, S1.nodup_toList, fun x hx y hy hxy =>
          Finset.disjoint_left.mp hdisj01 (Finset.mem_toList.mp hx) (Finset.mem_toList.mp (hxy ▸ hy))⟩
      have hS012 : (S0.toList ++ S1.toList ++ S2.toList).Nodup := List.nodup_append.mpr
        ⟨hS01, S2.nodup_toList, fun x hx y hy hxy => by
          subst hxy; rcases List.mem_append.mp hx with h | h
          · exact Finset.disjoint_left.mp hdisj02 (Finset.mem_toList.mp h) (Finset.mem_toList.mp hy)
          · exact Finset.disjoint_left.mp hdisj12 (Finset.mem_toList.mp h) (Finset.mem_toList.mp hy)⟩
      have hL2S : (L2 ++ (S0.toList ++ S1.toList ++ S2.toList)).Nodup := List.nodup_append.mpr
        ⟨hL2_nd, hS012, fun x hx y hy hxy => by
          subst hxy
          have hx2 : x ∈ lowVertsOf G 2 := hL2_toFinset ▸ List.mem_toFinset.mpr hx
          rcases List.mem_append.mp hy with h01 | h2
          · rcases List.mem_append.mp h01 with h0 | h1
            · exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp h0)).2 hx2
            · exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp h1)).2 hx2
          · exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp h2)).2 hx2⟩
      have hL_eq : L = [u₀, u₁, u₂] ++ (L2 ++ (S0.toList ++ S1.toList ++ S2.toList)) := by
        simp [L, List.append_assoc]
      rw [hL_eq, List.nodup_append]
      refine ⟨by simp [hu01, hu02, hu12], hL2S, fun x hx y hy hxy => ?_⟩
      subst hxy
      have hxH : x ∈ highVerts G := by rw [hH012]; simpa using hx
      have hxL : x ∈ lowVerts G := by
        rcases List.mem_append.mp hy with h2 | hS
        · exact mem_lowVerts.mpr (mem_lowVertsOf.mp (hL2_toFinset ▸ List.mem_toFinset.mpr h2)).1
        · rcases List.mem_append.mp hS with h01 | h2
          · rcases List.mem_append.mp h01 with h0 | h1
            · exact hG.adj_high_mem_low hu₀H
                ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp h0)).1)
            · exact hG.adj_high_mem_low hu₁H
                ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp h1)).1)
          · exact hG.adj_high_mem_low hu₂H
              ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp h2)).1)
      exact Finset.disjoint_left.mp disjoint_lowVerts_highVerts hxL hxH
    let e := m17EquivOfPrefix L hL_nd
    -- Spec check via mem_specsH3_of_conds
    have hspec : (Fintype.card V, eM, D0, D1, D2, 0) ∈ specsH3 :=
      mem_specsH3_of_conds h1617 heM3 hD0_ge hD1_ge hD2_ge hD0_bd hD1_bd hD2_bd
        hD0_odd hD1_odd hD2_odd hsum_le (by omega) hs0 hs1 hs2 hs3 hspec17
    have hL_0 : L[0]'(by omega) = u₀ := rfl
    have hL_1 : L[1]'(by omega) = u₁ := rfl
    have hL_2 : L[2]'(by omega) = u₂ := rfl
    have hL_uAt : ∀ (i : ℕ) (hi : i < 3), L[i]'(by omega) = uAt i := by
      intro i hi; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> rfl
    have hL_L2 : ∀ (k : ℕ) (hk : k < eM), L[3 + k]'(by omega) = L2[k]'(by omega) := by
      intro k hk
      have hL_eq : L = [u₀, u₁, u₂] ++ (L2 ++ (S0.toList ++ S1.toList ++ S2.toList)) := by
        simp [L, List.append_assoc]
      have h3 : ([u₀, u₁, u₂] : List V).length = 3 := rfl
      simp only [hL_eq]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      congr 1; omega
    have hL_S0 : ∀ (i : ℕ) (hi : i < D0 - dM0), L[3 + eM + i]'(by omega) ∈ S0 := by
      intro i hi
      have hpre : ([u₀, u₁, u₂] ++ L2).length = 3 + eM := by simp [hL2_len]; omega
      have hL_eq : L = ([u₀, u₁, u₂] ++ L2) ++ (S0.toList ++ (S1.toList ++ S2.toList)) := by
        simp [L, List.append_assoc]
      simp only [hL_eq]
      rw [List.getElem_append_right (hpre.le.trans (Nat.le_add_right _ _)),
        List.getElem_append_left (by rw [hpre, Nat.add_sub_cancel_left, Finset.length_toList, hS0card]; exact hi)]
      exact Finset.mem_toList.mp (List.getElem_mem _)
    have hL_S1 : ∀ (i : ℕ) (hi : i < D1 - dM1), L[3 + eM + (D0 - dM0) + i]'(by omega) ∈ S1 := by
      intro i hi
      have hpre : ([u₀, u₁, u₂] ++ L2 ++ S0.toList).length = 3 + eM + (D0 - dM0) := by
        simp [hL2_len, Finset.length_toList, hS0card]; omega
      have hL_eq : L = ([u₀, u₁, u₂] ++ L2 ++ S0.toList) ++ (S1.toList ++ S2.toList) := by
        simp [L, List.append_assoc]
      simp only [hL_eq]
      rw [List.getElem_append_right (hpre.le.trans (Nat.le_add_right _ _)),
        List.getElem_append_left (by rw [hpre, Nat.add_sub_cancel_left, Finset.length_toList, hS1card]; exact hi)]
      exact Finset.mem_toList.mp (List.getElem_mem _)
    have hL_S2 : ∀ (i : ℕ) (hi : i < D2 - dM2),
        L[3 + eM + (D0 - dM0) + (D1 - dM1) + i]'(by omega) ∈ S2 := by
      intro i hi
      have hpre : ([u₀, u₁, u₂] ++ L2 ++ S0.toList ++ S1.toList).length =
          3 + eM + (D0 - dM0) + (D1 - dM1) := by
        simp [hL2_len, Finset.length_toList, hS0card, hS1card]; omega
      dsimp only [L]
      rw [List.getElem_append_right (hpre.le.trans (Nat.le_add_right _ _))]
      exact Finset.mem_toList.mp (List.getElem_mem _)
    have he0 : e ⟨0, by omega⟩ = u₀ := (m17EquivOfPrefix_lt L hL_nd (by omega) (by omega)).trans hL_0
    have he1 : e ⟨1, by omega⟩ = u₁ := (m17EquivOfPrefix_lt L hL_nd (by omega) (by omega)).trans hL_1
    have he2 : e ⟨2, by omega⟩ = u₂ := (m17EquivOfPrefix_lt L hL_nd (by omega) (by omega)).trans hL_2
    have hdeg : ∀ i : Fin (Fintype.card V), G.degree (e i) = degOf [(0, D0), (1, D1), (2, D2)] i := by
      intro i; rw [degOf_three_eval]
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceIte]; rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, he0]
      · simp only [hi0, ↓reduceIte]
        by_cases hi1 : i.1 = 1
        · simp only [hi1, ↓reduceIte]; rw [show i = ⟨1, by omega⟩ from Fin.ext hi1, he1]
        · simp only [hi1, ↓reduceIte]
          by_cases hi2 : i.1 = 2
          · simp only [hi2, ↓reduceIte]; rw [show i = ⟨2, by omega⟩ from Fin.ext hi2, he2]
          · simp only [hi2, ↓reduceIte]
            exact hlow_other _
              (by rw [← he0]; exact fun h => hi0 (congrArg Fin.val (e.injective h)))
              (by rw [← he1]; exact fun h => hi1 (congrArg Fin.val (e.injective h)))
              (by rw [← he2]; exact fun h => hi2 (congrArg Fin.val (e.injective h)))
    have hL_le_V : L.length ≤ Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hL_nd, ← Finset.card_univ]; exact Finset.card_le_univ _
    have hlenM : (ddMEdgesH3 eM).length = eM := m17_ddMEdgesH3_len eM heM_mem
    have hE_eq : m17EdgesH3 eM D0 D1 D2 0 = ddEdgesH3 eM D0 D1 D2 := by simp [m17EdgesH3]
    have hN_eq : m17NonEdgesH3 0 = [] := rfl
    have href := refuted_h3 (Fintype.card V) eM D0 D1 D2 0 hspec
    rw [hE_eq, hN_eq] at href
    refine false_of_dd16Init e hdeg no4 no8 no16 ?_ (fun _ h => by simp at h) ?_
      (fun _ h => by simp at h) href
    · intro p hp
      simp only [ddEdgesH3, ← hdM0, ← hdM1, ← hdM2, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (((⟨⟨⟨a', b'⟩, k⟩, hmem, rfl | rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
      · have hzip := List.mem_zipIdx hmem
        have hpe := m17_ddMEdgesH3_bounds eM heM_mem (a', b') (hzip.2.2 ▸ List.getElem_mem _)
        dsimp only; exact ⟨by omega, by omega⟩
      · have hzip := List.mem_zipIdx hmem
        have hpe := m17_ddMEdgesH3_bounds eM heM_mem (a', b') (hzip.2.2 ▸ List.getElem_mem _)
        dsimp only; exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
    · intro p hp h1 h2
      simp only [ddEdgesH3, ← hdM0, ← hdM1, ← hdM2, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (((⟨⟨⟨a', b'⟩, k⟩, hmem, rfl | rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
      · have hzip := List.mem_zipIdx hmem
        have hk : k < eM := by omega
        have hpe := m17_ddMEdgesH3_bounds eM heM_mem (a', b') (hzip.2.2 ▸ List.getElem_mem _)
        dsimp only at h1 h2 ⊢
        rw [m17EquivOfPrefix_lt L hL_nd (by omega) h1, m17EquivOfPrefix_lt L hL_nd (by omega) h2,
          hL_uAt a' hpe.1, hL_L2 k hk]
        dsimp only [L2]; rw [List.getElem_map, List.getElem_attach]
        have hget : (ddMEdgesH3 eM)[k]'(by omega) = (a', b') := by simpa using hzip.2.2.symm
        simpa [hget] using (hl2a ((ddMEdgesH3 eM)[k]'(by omega)) (List.getElem_mem (by omega))).symm
      · have hzip := List.mem_zipIdx hmem
        have hk : k < eM := by omega
        have hpe := m17_ddMEdgesH3_bounds eM heM_mem (a', b') (hzip.2.2 ▸ List.getElem_mem _)
        dsimp only at h1 h2 ⊢
        rw [m17EquivOfPrefix_lt L hL_nd (by omega) h1, m17EquivOfPrefix_lt L hL_nd (by omega) h2,
          hL_uAt b' hpe.2.1, hL_L2 k hk]
        dsimp only [L2]; rw [List.getElem_map, List.getElem_attach]
        have hget : (ddMEdgesH3 eM)[k]'(by omega) = (a', b') := by simpa using hzip.2.2.symm
        simpa [hget] using (hl2b ((ddMEdgesH3 eM)[k]'(by omega)) (List.getElem_mem (by omega))).symm
      · rw [m17EquivOfPrefix_lt L hL_nd (by omega) h1, m17EquivOfPrefix_lt L hL_nd (by omega) h2, hL_0]
        exact (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (hL_S0 i hi)).1
      · rw [m17EquivOfPrefix_lt L hL_nd (by omega) h1, m17EquivOfPrefix_lt L hL_nd (by omega) h2, hL_1]
        exact (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (hL_S1 i hi)).1
      · rw [m17EquivOfPrefix_lt L hL_nd (by omega) h1, m17EquivOfPrefix_lt L hL_nd (by omega) h2, hL_2]
        exact (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (hL_S2 i hi)).1

end CaseH3

/-! ### Case `h = 4` (`n ∈ {16, 17}`, paw doubling graph) -/

section CaseH4

/-- Any `C₄`-free simple graph `M` on a `4`-element vertex type with `4` edges is isomorphic to the
paw graph (triangle `{h₀, h₁, h₂}` plus pendant edge `h₀-h₃`). -/
private theorem exists_paw_of_four_edges {W : Type u} [Fintype W] [DecidableEq W]
    {M : SimpleGraph W} [DecidableRel M.Adj]
    (hcard : Fintype.card W = 4) (hno4 : ¬HasCycleOfLength M 4)
    (hedges : #M.edgeFinset = 4) :
    ∃ h₀ h₁ h₂ h₃ : W,
      [h₀, h₁, h₂, h₃].Nodup ∧
      M.Adj h₀ h₁ ∧ M.Adj h₀ h₂ ∧ M.Adj h₁ h₂ ∧ M.Adj h₀ h₃ ∧
      ¬M.Adj h₁ h₃ ∧ ¬M.Adj h₂ h₃ := by
  -- Complement Mᶜ has 6 - 4 = 2 edges on 4 vertices
  have hcompl_card : #Mᶜ.edgeFinset = 2 := by
    have hdisj : Disjoint M.edgeFinset Mᶜ.edgeFinset := Finset.disjoint_left.mpr fun e h1 h2 => by
      induction e using Sym2.ind with
      | _ a b =>
        have hM : M.Adj a b := M.mem_edgeFinset.mp h1
        have hMc : Mᶜ.Adj a b := Mᶜ.mem_edgeFinset.mp h2
        exact hMc.2 hM
    have hunion : M.edgeFinset ∪ Mᶜ.edgeFinset = (⊤ : SimpleGraph W).edgeFinset := by
      ext e; induction e using Sym2.ind with
      | _ a b =>
        simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset]
        by_cases h : M.Adj a b
        · exact ⟨fun _ => h.ne, fun _ => Or.inl h⟩
        · exact ⟨fun h' => h'.elim (fun h1 => (h h1).elim) (fun h2 => h2.1), fun hne => Or.inr ⟨hne, h⟩⟩
    have htop : #(⊤ : SimpleGraph W).edgeFinset = 6 := by
      have := (⊤ : SimpleGraph W).sum_degrees_eq_twice_card_edges
      have hdeg : ∀ w : W, (⊤ : SimpleGraph W).degree w = 3 := fun w => by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hnw : (⊤ : SimpleGraph W).neighborFinset w = Finset.univ.erase w := by
          ext x; simp [ne_comm]
        rw [hnw, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
      rw [Finset.sum_congr rfl fun w _ => hdeg w, Finset.sum_const, Finset.card_univ, hcard,
        smul_eq_mul] at this
      omega
    have hadd := Finset.card_union_of_disjoint hdisj
    rw [hunion, htop, hedges] at hadd
    omega
  obtain ⟨e₁, e₂, he12, heq⟩ := Finset.card_eq_two.mp hcompl_card
  have he1 : e₁ ∈ Mᶜ.edgeFinset := by rw [heq]; simp
  have he2 : e₂ ∈ Mᶜ.edgeFinset := by rw [heq]; simp
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      have hab_c : Mᶜ.Adj a b := Mᶜ.mem_edgeFinset.mp he1
      have hcd_c : Mᶜ.Adj c d := Mᶜ.mem_edgeFinset.mp he2
      have hab : a ≠ b := hab_c.1
      have hcd : c ≠ d := hcd_c.1
      have hadj_of_ne : ∀ x y : W, x ≠ y → s(x, y) ≠ s(a, b) → s(x, y) ≠ s(c, d) → M.Adj x y := by
        intro x y hxy h1 h2
        by_contra hno
        have hmem : s(x, y) ∈ Mᶜ.edgeFinset := Mᶜ.mem_edgeFinset.mpr ⟨hxy, hno⟩
        rw [heq, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h <;> contradiction
      -- Helper when the two missing edges share a vertex p (missing edges p-q and p-r)
      have mk_paw : ∀ (p q r : W), p ≠ q → p ≠ r → q ≠ r →
          ({s(p, q), s(p, r)} : Finset (Sym2 W)) = {s(a, b), s(c, d)} →
          ∃ h₀ h₁ h₂ h₃ : W, [h₀, h₁, h₂, h₃].Nodup ∧
            M.Adj h₀ h₁ ∧ M.Adj h₀ h₂ ∧ M.Adj h₁ h₂ ∧ M.Adj h₀ h₃ ∧
            ¬M.Adj h₁ h₃ ∧ ¬M.Adj h₂ h₃ := by
        intro p q r hpq hpr hqr hset
        have hsub : #({p, q, r} : Finset W) = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]), Finset.card_pair hqr]
        have hpos : 0 < #(Finset.univ \ ({p, q, r} : Finset W)) := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hsub]; omega
        obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or, not_or] at hs
        obtain ⟨-, hsp, hsq, hsr⟩ := hs
        have hmiss : ∀ x y : W, s(x, y) ∈ ({s(p, q), s(p, r)} : Finset (Sym2 W)) → ¬M.Adj x y := fun x y hm => by
          rw [hset, ← heq, SimpleGraph.mem_edgeFinset] at hm; exact hm.2
        have hne_miss : ∀ x y : W, x ≠ y → s(x, y) ≠ s(p, q) → s(x, y) ≠ s(p, r) → M.Adj x y := by
          intro x y hxy h1 h2
          refine hadj_of_ne x y hxy ?_ ?_ <;> intro hm
          · have : s(x, y) ∈ ({s(p, q), s(p, r)} : Finset (Sym2 W)) := by rw [hset, hm]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h | h <;> contradiction
          · have : s(x, y) ∈ ({s(p, q), s(p, r)} : Finset (Sym2 W)) := by rw [hset, hm]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h | h <;> contradiction
        refine ⟨s, q, r, p, by simp [hsq, hsr, hsp, hqr, hpq.symm, hpr.symm], ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact hne_miss s q hsq (fun h => by rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩ <;> contradiction)
            (fun h => by rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> contradiction)
        · exact hne_miss s r hsr (fun h => by rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> contradiction)
            (fun h => by rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩ <;> contradiction)
        · exact hne_miss q r hqr
            (fun h => by rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hpq h1.symm; exact hpr h2.symm)
            (fun h => by rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hpq h1.symm; exact hqr h1)
        · exact hne_miss s p hsp (fun h => by rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> contradiction)
            (fun h => by rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> contradiction)
        · exact fun hadj => hmiss p q (by simp) hadj.symm
        · exact fun hadj => hmiss p r (by simp) hadj.symm
      by_cases hac : a = c
      · subst hac; have hbd : b ≠ d := fun h => he12 (by subst h; rfl)
        exact mk_paw a b d hab hcd hbd rfl
      · by_cases had : a = d
        · subst had; have hbc : b ≠ c := fun h => he12 (by subst h; exact Sym2.eq_swap)
          exact mk_paw a b c hab hcd.symm hbc (by rw [Sym2.eq_swap (a := c) (b := a)])
        · by_cases hbc : b = c
          · subst hbc; have had' : a ≠ d := had
            exact mk_paw b a d hab.symm hcd had' (by rw [Sym2.eq_swap (a := a) (b := b)])
          · by_cases hbd : b = d
            · subst hbd
              exact mk_paw b a c hab.symm hcd.symm hac
                (by rw [Sym2.eq_swap (a := a) (b := b), Sym2.eq_swap (a := c) (b := b)])
            · -- Two disjoint missing edges s(a, b) and s(c, d) → a-c-b-d-a is a C₄ in M!
              exfalso
              have h1 : M.Adj a c := hadj_of_ne a c hac
                (fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hbc h2.symm; exact hab h1)
                (fun h => by rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hac h1; exact had h1)
              have h2 : M.Adj c b := hadj_of_ne c b (Ne.symm hbc)
                (fun h => by rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hac h1.symm; exact hbc h1.symm)
                (fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hbd h2; exact hcd h1)
              have h3 : M.Adj b d := hadj_of_ne b d hbd
                (fun h => by rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hab h1.symm; exact had h2.symm)
                (fun h => by rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hbc h1; exact hbd h1)
              have h4 : M.Adj d a := hadj_of_ne d a (Ne.symm had)
                (fun h => by rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact had h1.symm; exact hbd h1.symm)
                (fun h => by rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hcd h1.symm; exact hac h2)
              exact hno4 (hasCycleOfLength_four h1 h2 h3 h4 hab hcd)

theorem false_of_h4 {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    (h1617 : Fintype.card V = 16 ∨ Fintype.card V = 17)
    (hh : #(highVerts G) = 4) : False := by
  have no4 : ¬HasCycleOfLength G 4 := fun h => hG.no_dyadic h.hasDyadicCycle_of_four
  have no8 : ¬HasCycleOfLength G 8 := fun h => hG.no_dyadic h.hasDyadicCycle_of_eight
  have no16 : ¬HasCycleOfLength G 16 := fun h => hG.no_dyadic ⟨4, by simpa using h⟩
  have hsum_lo : 16 ≤ ∑ u ∈ highVerts G, G.degree u := by
    calc 16 = ∑ _u ∈ highVerts G, 4 := by rw [Finset.sum_const, hh, smul_eq_mul]
      _ ≤ ∑ u ∈ highVerts G, G.degree u := Finset.sum_le_sum fun u hu => mem_highVerts.mp hu
  have hsum_hi := m17_sum_degrees_high_le hG
  have hl2_le := hG.card_lowVertsOf_two_le_four_of_high_eq_four hh
  have hev := m17_handshaking_high_low hG.min_deg
  rw [hh] at hsum_hi hev
  obtain ⟨m_ev, hm_ev⟩ := hev
  have hsum_eq : ∑ u ∈ highVerts G, G.degree u = Fintype.card V := by omega
  have hl2_eq : #(lowVertsOf G 2) = 4 := by omega
  -- Apply exists_paw_of_four_edges to M = doublingGraph G
  have hM_card : Fintype.card (highVerts G) = 4 := by rw [Fintype.card_coe, hh]
  have hM_no4 : ¬HasCycleOfLength (doublingGraph G) 4 := fun h =>
    hG.doublingGraph_no_dyadic_cycle h.hasDyadicCycle_of_four
  have hM_edges : #(doublingGraph G).edgeFinset = 4 := by
    rw [← hG.card_lowVertsOf_two_eq_card_edges, hl2_eq]
  obtain ⟨a₀, a₁, a₂, a₃, ha_nd, hM01, hM02, hM12, hM03, hM13, hM23⟩ :=
    exists_paw_of_four_edges hM_card hM_no4 hM_edges
  -- Orient {a₁, a₂} so that if a₂ has degree 5 (at n = 17), we swap a₁ ↔ a₂!
  have horient : ∃ (h₀ h₁ h₂ h₃ : highVerts G),
      [h₀, h₁, h₂, h₃].Nodup ∧
      (doublingGraph G).Adj h₀ h₁ ∧ (doublingGraph G).Adj h₀ h₂ ∧
      (doublingGraph G).Adj h₁ h₂ ∧ (doublingGraph G).Adj h₀ h₃ ∧
      ¬(doublingGraph G).Adj h₁ h₃ ∧ ¬(doublingGraph G).Adj h₂ h₃ ∧
      G.degree h₂.1 = 4 := by
    by_cases hd2 : G.degree a₂.1 = 4
    · exact ⟨a₀, a₁, a₂, a₃, ha_nd, hM01, hM02, hM12, hM03, hM13, hM23, hd2⟩
    · -- Swap a₁ ↔ a₂; since ∑ deg = n ≤ 17 and all deg ≥ 4, at most one has deg > 4, so deg a₁ = 4!
      have hd1 : G.degree a₁.1 = 4 := by
        have huniq : Finset.univ = ({a₀, a₁, a₂, a₃} : Finset (highVerts G)) := by
          refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
          rw [Finset.card_univ, hM_card]
          have h4 := List.toFinset_card_of_nodup ha_nd
          simpa using h4.symm.le
        have hsum4 : G.degree a₀.1 + G.degree a₁.1 + G.degree a₂.1 + G.degree a₃.1 = Fintype.card V := by
          have hs : ∑ x ∈ (Finset.univ : Finset (highVerts G)), G.degree x.1 = ∑ u ∈ highVerts G, G.degree u :=
            Finset.sum_attach (highVerts G) (fun u => G.degree u)
          rw [hsum_eq] at hs
          rw [huniq] at hs
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at ha_nd
          rw [Finset.sum_insert (by simp [ha_nd.1]), Finset.sum_insert (by simp [ha_nd.2.1]),
            Finset.sum_pair ha_nd.2.2.1] at hs
          omega
        have d0 := mem_highVerts.mp a₀.2
        have d1 := mem_highVerts.mp a₁.2
        have d2 := mem_highVerts.mp a₂.2
        have d3 := mem_highVerts.mp a₃.2
        omega
      refine ⟨a₀, a₂, a₁, a₃, ?_, hM02, hM01, hM12.symm, hM03, hM23, hM13, hd1⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
        not_false_eq_true, and_true] at ha_nd ⊢
      exact ⟨⟨ha_nd.1.2.1, ha_nd.1.1, ha_nd.1.2.2⟩, ⟨Ne.symm ha_nd.2.1.1, ha_nd.2.2⟩, ha_nd.2.1.2⟩
  obtain ⟨h₀, h₁, h₂, h₃, hh_nd, h01M, h02M, h12M, h03M, h13M, h23M, hd2⟩ := horient
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hh_nd
  have hne01 : h₀.1 ≠ h₁.1 := fun h => hh_nd.1.1 (Subtype.ext h)
  have hne02 : h₀.1 ≠ h₂.1 := fun h => hh_nd.1.2.1 (Subtype.ext h)
  have hne03 : h₀.1 ≠ h₃.1 := fun h => hh_nd.1.2.2 (Subtype.ext h)
  have hne12 : h₁.1 ≠ h₂.1 := fun h => hh_nd.2.1.1 (Subtype.ext h)
  have hne13 : h₁.1 ≠ h₃.1 := fun h => hh_nd.2.1.2 (Subtype.ext h)
  have hne23 : h₂.1 ≠ h₃.1 := fun h => hh_nd.2.2.1 (Subtype.ext h)
  have hH_eq : highVerts G = {h₀.1, h₁.1, h₂.1, h₃.1} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl; exact h₀.2; exact h₁.2; exact h₂.2; exact h₃.2
    · rw [hh, Finset.card_insert_of_notMem (by simp [hne01, hne02, hne03]),
        Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
  have hsum4 : G.degree h₀.1 + G.degree h₁.1 + G.degree h₂.1 + G.degree h₃.1 = Fintype.card V := by
    have hs := hsum_eq
    rw [hH_eq, Finset.sum_insert (by simp [hne01, hne02, hne03]),
      Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_pair hne23] at hs
    omega
  have d0_ge : 4 ≤ G.degree h₀.1 := mem_highVerts.mp h₀.2
  have d1_ge : 4 ≤ G.degree h₁.1 := mem_highVerts.mp h₁.2
  have d3_ge : 4 ≤ G.degree h₃.1 := mem_highVerts.mp h₃.2
  let pos5 : ℕ := if G.degree h₀.1 = 5 then 0 else if G.degree h₁.1 = 5 then 1 else if G.degree h₃.1 = 5 then 3 else 4
  have hpos5_spec : (Fintype.card V, pos5) ∈ specsH4 ∧
      G.degree h₀.1 = (if pos5 == 0 then 5 else 4) ∧
      G.degree h₁.1 = (if pos5 == 1 then 5 else 4) ∧
      G.degree h₂.1 = 4 ∧
      G.degree h₃.1 = (if pos5 == 3 then 5 else 4) ∧
      (Fintype.card V = 16 ↔ ¬pos5 < 4) := by
    dsimp only [pos5]
    rcases h1617 with h16 | h17
    · rw [h16] at hsum4
      have : G.degree h₀.1 = 4 ∧ G.degree h₁.1 = 4 ∧ G.degree h₃.1 = 4 := by omega
      simp [h16, this.1, this.2.1, this.2.2, hd2, specsH4]
    · rw [h17] at hsum4
      have hcases : (G.degree h₀.1 = 5 ∧ G.degree h₁.1 = 4 ∧ G.degree h₃.1 = 4) ∨
          (G.degree h₀.1 = 4 ∧ G.degree h₁.1 = 5 ∧ G.degree h₃.1 = 4) ∨
          (G.degree h₀.1 = 4 ∧ G.degree h₁.1 = 4 ∧ G.degree h₃.1 = 5) := by omega
      rcases hcases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> simp [h17, a, b, c, hd2, specsH4]
  obtain ⟨hsp4, hd0_eq, hd1_eq, hd2_eq, hd3_eq, h16_iff⟩ := hpos5_spec
  -- Extract the 4 L₂ witnesses w₀₁, w₀₂, w₁₂, w₀₃
  obtain ⟨w01, hw01_2, hw01_0, hw01_1⟩ := h01M.2
  obtain ⟨w02, hw02_2, hw02_0, hw02_2'⟩ := h02M.2
  obtain ⟨w12, hw12_2, hw12_1, hw12_2'⟩ := h12M.2
  obtain ⟨w03, hw03_2, hw03_0, hw03_3⟩ := h03M.2
  have hw_uniq : ∀ {u v a b c d : V}, u ∈ lowVertsOf G 2 → v ∈ lowVertsOf G 2 →
      a ∈ highVerts G → b ∈ highVerts G → c ∈ highVerts G → d ∈ highVerts G →
      a ≠ b → c ≠ d → G.Adj u a → G.Adj u b → G.Adj v c → G.Adj v d →
      ({a, b} : Finset V) ≠ {c, d} → u ≠ v := by
    intro u v a b c d hu hv ha hb hc hd hab hcd hua hub hvc hvd hpair huv
    subst huv
    have s1 := highNbrs_eq_pair hu ha hb hab hua hub
    have s2 := highNbrs_eq_pair hv hc hd hcd hvc hvd
    exact hpair (s1.symm.trans s2)
  have hw01_02 : w01 ≠ w02 := hw_uniq hw01_2 hw02_2 h₀.2 h₁.2 h₀.2 h₂.2 hne01 hne02 hw01_0 hw01_1 hw02_0 hw02_2'
    (fun h => by have : h₁.1 ∈ ({h₀.1, h₂.1} : Finset V) := by rw [← h]; simp
                 simp only [Finset.mem_insert, Finset.mem_singleton] at this
                 rcases this with e | e; exact hne01 e.symm; exact hne12 e)
  have hw01_12 : w01 ≠ w12 := hw_uniq hw01_2 hw12_2 h₀.2 h₁.2 h₁.2 h₂.2 hne01 hne12 hw01_0 hw01_1 hw12_1 hw12_2'
    (fun h => by have : h₀.1 ∈ ({h₁.1, h₂.1} : Finset V) := by rw [← h]; simp
                 simp only [Finset.mem_insert, Finset.mem_singleton] at this
                 rcases this with e | e; exact hne01 e; exact hne02 e)
  have hw01_03 : w01 ≠ w03 := hw_uniq hw01_2 hw03_2 h₀.2 h₁.2 h₀.2 h₃.2 hne01 hne03 hw01_0 hw01_1 hw03_0 hw03_3
    (fun h => by have : h₁.1 ∈ ({h₀.1, h₃.1} : Finset V) := by rw [← h]; simp
                 simp only [Finset.mem_insert, Finset.mem_singleton] at this
                 rcases this with e | e; exact hne01 e.symm; exact hne13 e)
  have hw02_12 : w02 ≠ w12 := hw_uniq hw02_2 hw12_2 h₀.2 h₂.2 h₁.2 h₂.2 hne02 hne12 hw02_0 hw02_2' hw12_1 hw12_2'
    (fun h => by have : h₀.1 ∈ ({h₁.1, h₂.1} : Finset V) := by rw [← h]; simp
                 simp only [Finset.mem_insert, Finset.mem_singleton] at this
                 rcases this with e | e; exact hne01 e; exact hne02 e)
  have hw02_03 : w02 ≠ w03 := hw_uniq hw02_2 hw03_2 h₀.2 h₂.2 h₀.2 h₃.2 hne02 hne03 hw02_0 hw02_2' hw03_0 hw03_3
    (fun h => by have : h₂.1 ∈ ({h₀.1, h₃.1} : Finset V) := by rw [← h]; simp
                 simp only [Finset.mem_insert, Finset.mem_singleton] at this
                 rcases this with e | e; exact hne02 e.symm; exact hne23 e)
  have hw12_03 : w12 ≠ w03 := hw_uniq hw12_2 hw03_2 h₁.2 h₂.2 h₀.2 h₃.2 hne12 hne03 hw12_1 hw12_2' hw03_0 hw03_3
    (fun h => by have : h₁.1 ∈ ({h₀.1, h₃.1} : Finset V) := by rw [← h]; simp
                 simp only [Finset.mem_insert, Finset.mem_singleton] at this
                 rcases this with e | e; exact hne01 e.symm; exact hne13 e)
  have hL2_eq : lowVertsOf G 2 = {w01, w02, w12, w03} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl; exact hw01_2; exact hw02_2; exact hw12_2; exact hw03_2
    · rw [hl2_eq, Finset.card_insert_of_notMem (by simp [hw01_02, hw01_12, hw01_03]),
        Finset.card_insert_of_notMem (by simp [hw02_12, hw02_03]), Finset.card_pair hw12_03]
  -- Non-adjacencies between w's and non-incident h's (from highNbrs_eq_pair)
  have hw_not_adj : ∀ {w a b c : V}, w ∈ lowVertsOf G 2 → a ∈ highVerts G → b ∈ highVerts G →
      c ∈ highVerts G → a ≠ b → c ≠ a → c ≠ b → G.Adj w a → G.Adj w b → ¬G.Adj w c := by
    intro w a b c hw ha hb hc hab hca hcb hwa hwb hwc
    have hs := highNbrs_eq_pair hw ha hb hab hwa hwb
    have hm : c ∈ ({a, b} : Finset V) := by
      rw [← hs]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwc, mem_highVerts.mp hc⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> contradiction
  let S0 : Finset V := G.neighborFinset h₀.1 \ lowVertsOf G 2
  let S1 : Finset V := G.neighborFinset h₁.1 \ lowVertsOf G 2
  let S2 : Finset V := G.neighborFinset h₂.1 \ lowVertsOf G 2
  let S3 : Finset V := G.neighborFinset h₃.1 \ lowVertsOf G 2
  have hS0_c : #S0 = G.degree h₀.1 - 3 := by
    have hI : G.neighborFinset h₀.1 ∩ lowVertsOf G 2 = {w01, w02, w03} := by
      ext v; rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, hL2_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hv0, rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact (hw_not_adj hw12_2 h₁.2 h₂.2 h₀.2 hne12 hne01 hne02 hw12_1 hw12_2' hv0.symm).elim
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨hw01_0.symm, Or.inl rfl⟩
        · exact ⟨hw02_0.symm, Or.inr (Or.inl rfl)⟩
        · exact ⟨hw03_0.symm, Or.inr (Or.inr (Or.inr rfl))⟩
    have hsp := Finset.card_sdiff_add_card_inter (G.neighborFinset h₀.1) (lowVertsOf G 2)
    rw [G.card_neighborFinset_eq_degree, hI, Finset.card_insert_of_notMem (by simp [hw01_02, hw01_03]),
      Finset.card_pair hw02_03] at hsp
    change #S0 + 3 = G.degree h₀.1 at hsp; omega
  have hS1_c : #S1 = G.degree h₁.1 - 2 := by
    have hI : G.neighborFinset h₁.1 ∩ lowVertsOf G 2 = {w01, w12} := by
      ext v; rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, hL2_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hv1, rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact (hw_not_adj hw02_2 h₀.2 h₂.2 h₁.2 hne02 hne01.symm hne12 hw02_0 hw02_2' hv1.symm).elim
        · exact Or.inr rfl
        · exact (hw_not_adj hw03_2 h₀.2 h₃.2 h₁.2 hne03 hne01.symm hne13 hw03_0 hw03_3 hv1.symm).elim
      · rintro (rfl | rfl)
        · exact ⟨hw01_1.symm, Or.inl rfl⟩
        · exact ⟨hw12_1.symm, Or.inr (Or.inr (Or.inl rfl))⟩
    have hsp := Finset.card_sdiff_add_card_inter (G.neighborFinset h₁.1) (lowVertsOf G 2)
    rw [G.card_neighborFinset_eq_degree, hI, Finset.card_pair hw01_12] at hsp
    change #S1 + 2 = G.degree h₁.1 at hsp; omega
  have hS2_c : #S2 = 2 := by
    have hI : G.neighborFinset h₂.1 ∩ lowVertsOf G 2 = {w02, w12} := by
      ext v; rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, hL2_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hv2, rfl | rfl | rfl | rfl⟩
        · exact (hw_not_adj hw01_2 h₀.2 h₁.2 h₂.2 hne01 hne02.symm hne12.symm hw01_0 hw01_1 hv2.symm).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hw_not_adj hw03_2 h₀.2 h₃.2 h₂.2 hne03 hne02.symm hne23 hw03_0 hw03_3 hv2.symm).elim
      · rintro (rfl | rfl)
        · exact ⟨hw02_2'.symm, Or.inr (Or.inl rfl)⟩
        · exact ⟨hw12_2'.symm, Or.inr (Or.inr (Or.inl rfl))⟩
    have hsp := Finset.card_sdiff_add_card_inter (G.neighborFinset h₂.1) (lowVertsOf G 2)
    rw [G.card_neighborFinset_eq_degree, hd2, hI, Finset.card_pair hw02_12] at hsp
    change #S2 + 2 = 4 at hsp; omega
  have hS3_c : #S3 = G.degree h₃.1 - 1 := by
    have hI : G.neighborFinset h₃.1 ∩ lowVertsOf G 2 = {w03} := by
      ext v; rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, hL2_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hv3, rfl | rfl | rfl | rfl⟩
        · exact (hw_not_adj hw01_2 h₀.2 h₁.2 h₃.2 hne01 hne03.symm hne13.symm hw01_0 hw01_1 hv3.symm).elim
        · exact (hw_not_adj hw02_2 h₀.2 h₂.2 h₃.2 hne02 hne03.symm hne23.symm hw02_0 hw02_2' hv3.symm).elim
        · exact (hw_not_adj hw12_2 h₁.2 h₂.2 h₃.2 hne12 hne13.symm hne23.symm hw12_1 hw12_2' hv3.symm).elim
        · rfl
      · rintro rfl; exact ⟨hw03_3.symm, Or.inr (Or.inr (Or.inr rfl))⟩
    have hsp := Finset.card_sdiff_add_card_inter (G.neighborFinset h₃.1) (lowVertsOf G 2)
    rw [G.card_neighborFinset_eq_degree, hI, Finset.card_singleton] at hsp
    change #S3 + 1 = G.degree h₃.1 at hsp; omega
  have hdisjS : ∀ {x y : V}, x ∈ highVerts G → y ∈ highVerts G → x ≠ y →
      Disjoint (G.neighborFinset x \ lowVertsOf G 2) (G.neighborFinset y \ lowVertsOf G 2) := by
    intro x y hx hy hxy
    refine Finset.disjoint_left.mpr fun z hzx hzy => ?_
    have hzL : z ∈ lowVerts G := hG.adj_high_mem_low hx ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hzx).1)
    have hge2 : 2 ≤ #(Finset.univ.filter fun u => G.Adj z u ∧ 4 ≤ G.degree u) := by
      have hsub : ({x, y} : Finset V) ⊆ Finset.univ.filter fun u => G.Adj z u ∧ 4 ≤ G.degree u := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hzx).1).symm, mem_highVerts.mp hx⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hzy).1).symm, mem_highVerts.mp hy⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair hxy] at this; exact this
    have hle2 := hG.card_high_nbrs_le_two_of_low hzL
    exact (Finset.mem_sdiff.mp hzx).2 (mem_lowVertsOf.mpr ⟨mem_lowVerts.mp hzL, by omega⟩)
  -- Split S0, S1, S2, S3 into base (1 + 2 + 2 + 3 = 8 vertices) + optional 17th vertex
  let L0 := S0.toList
  let L1 := S1.toList
  let L2' := S2.toList
  let L3 := S3.toList
  have hL0l : L0.length = if pos5 == 0 then 2 else 1 := by
    rw [Finset.length_toList, hS0_c, hd0_eq]; split_ifs <;> rfl
  have hL1l : L1.length = if pos5 == 1 then 3 else 2 := by
    rw [Finset.length_toList, hS1_c, hd1_eq]; split_ifs <;> rfl
  have hL2l : L2'.length = 2 := by rw [Finset.length_toList, hS2_c]
  have hL3l : L3.length = if pos5 == 3 then 4 else 3 := by
    rw [Finset.length_toList, hS3_c, hd3_eq]; split_ifs <;> rfl
  let ext : List V :=
    if h0 : pos5 = 0 then [L0[1]'(by rw [hL0l, h0]; decide)]
    else if h1 : pos5 = 1 then [L1[2]'(by rw [hL1l, h1]; decide)]
    else if h3 : pos5 = 3 then [L3[3]'(by rw [hL3l, h3]; decide)]
    else []
  let L : List V := [h₀.1, h₁.1, h₂.1, h₃.1, w01, w02, w12, w03] ++
    L0.take 1 ++ L1.take 2 ++ L2' ++ L3.take 3 ++ ext
  -- Prove L is a permutation of [h0..h3, w01..w03] ++ L0 ++ L1 ++ L2' ++ L3, hence Nodup of length Fintype.card V!
  have hL_perm : L.Perm ([h₀.1, h₁.1, h₂.1, h₃.1, w01, w02, w12, w03] ++ L0 ++ L1 ++ L2' ++ L3) := by
    have hdrop_single : ∀ (xs : List V) (k : ℕ) (hlen : xs.length = k + 1),
        xs.drop k = [xs[k]'(by omega)] := by
      intro xs k hlen
      refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simp
    have h0_eq : L0 = L0.take 1 ++ L0.drop 1 := (List.take_append_drop 1 L0).symm
    have h1_eq : L1 = L1.take 2 ++ L1.drop 2 := (List.take_append_drop 2 L1).symm
    have h3_eq : L3 = L3.take 3 ++ L3.drop 3 := (List.take_append_drop 3 L3).symm
    have hpos_cases : pos5 = 0 ∨ pos5 = 1 ∨ pos5 = 3 ∨ pos5 = 4 := by
      dsimp only [pos5]; split_ifs <;> simp
    rcases hpos_cases with hp | hp | hp | hp
    · have hd0 : L0.drop 1 = [L0[1]'(by rw [hL0l, hp]; decide)] := hdrop_single L0 1 (by rw [hL0l, hp]; rfl)
      have hd1 : L1.drop 2 = [] := List.drop_eq_nil_iff.mpr (by rw [hL1l, hp]; decide)
      have hd3 : L3.drop 3 = [] := List.drop_eq_nil_iff.mpr (by rw [hL3l, hp]; decide)
      have hext : ext = L0.drop 1 := by simp [ext, hp, hd0]
      rw [show L = [h₀.1, h₁.1, h₂.1, h₃.1, w01, w02, w12, w03] ++ L0.take 1 ++ L1.take 2 ++ L2' ++ L3.take 3 ++ L0.drop 1 by simp [L, hext]]
      conv_rhs => rw [h0_eq, h1_eq, h3_eq, hd1, hd3]
      simp only [List.append_nil, List.append_assoc]
      exact List.Perm.append_left _ (List.Perm.append_left _ (by
        have := List.perm_append_comm (l₁ := L0.drop 1) (l₂ := L1.take 2 ++ (L2' ++ L3.take 3))
        simpa [List.append_assoc] using this.symm))
    · have hd0 : L0.drop 1 = [] := List.drop_eq_nil_iff.mpr (by rw [hL0l, hp]; decide)
      have hd1 : L1.drop 2 = [L1[2]'(by rw [hL1l, hp]; decide)] := hdrop_single L1 2 (by rw [hL1l, hp]; rfl)
      have hd3 : L3.drop 3 = [] := List.drop_eq_nil_iff.mpr (by rw [hL3l, hp]; decide)
      have hext : ext = L1.drop 2 := by simp [ext, hp, hd1]
      rw [show L = [h₀.1, h₁.1, h₂.1, h₃.1, w01, w02, w12, w03] ++ L0.take 1 ++ L1.take 2 ++ L2' ++ L3.take 3 ++ L1.drop 2 by simp [L, hext]]
      conv_rhs => rw [h0_eq, h1_eq, h3_eq, hd0, hd3]
      simp only [List.append_nil, List.append_assoc]
      exact List.Perm.append_left _ (List.Perm.append_left _ (List.Perm.append_left _ (by
        have := List.perm_append_comm (l₁ := L1.drop 2) (l₂ := L2' ++ L3.take 3)
        simpa [List.append_assoc] using this.symm)))
    · have hd0 : L0.drop 1 = [] := List.drop_eq_nil_iff.mpr (by rw [hL0l, hp]; decide)
      have hd1 : L1.drop 2 = [] := List.drop_eq_nil_iff.mpr (by rw [hL1l, hp]; decide)
      have hd3 : L3.drop 3 = [L3[3]'(by rw [hL3l, hp]; decide)] := hdrop_single L3 3 (by rw [hL3l, hp]; rfl)
      have hext : ext = L3.drop 3 := by simp [ext, hp, hd3]
      rw [show L = [h₀.1, h₁.1, h₂.1, h₃.1, w01, w02, w12, w03] ++ L0.take 1 ++ L1.take 2 ++ L2' ++ L3.take 3 ++ L3.drop 3 by simp [L, hext]]
      conv_rhs => rw [h0_eq, h1_eq, h3_eq, hd0, hd1]
      simp only [List.append_nil, List.append_assoc]; exact List.Perm.refl _
    · have hd0 : L0.drop 1 = [] := List.drop_eq_nil_iff.mpr (by rw [hL0l, hp]; decide)
      have hd1 : L1.drop 2 = [] := List.drop_eq_nil_iff.mpr (by rw [hL1l, hp]; decide)
      have hd3 : L3.drop 3 = [] := List.drop_eq_nil_iff.mpr (by rw [hL3l, hp]; decide)
      have hext : ext = [] := by simp [ext, hp]
      rw [show L = [h₀.1, h₁.1, h₂.1, h₃.1, w01, w02, w12, w03] ++ L0.take 1 ++ L1.take 2 ++ L2' ++ L3.take 3 ++ [] by simp [L, hext]]
      conv_rhs => rw [h0_eq, h1_eq, h3_eq, hd0, hd1, hd3]
      simp only [List.append_nil, List.append_assoc]; exact List.Perm.refl _
  have hbase_nd : ([h₀.1, h₁.1, h₂.1, h₃.1, w01, w02, w12, w03] ++ L0 ++ L1 ++ L2' ++ L3).Nodup := by
    have h01' := hdisjS h₀.2 h₁.2 hne01
    have h02' := hdisjS h₀.2 h₂.2 hne02
    have h03' := hdisjS h₀.2 h₃.2 hne03
    have h12' := hdisjS h₁.2 h₂.2 hne12
    have h13' := hdisjS h₁.2 h₃.2 hne13
    have h23' := hdisjS h₂.2 h₃.2 hne23
    have hL01 : (L0 ++ L1).Nodup := List.nodup_append.mpr ⟨S0.nodup_toList, S1.nodup_toList,
      fun x hx y hy hxy => Finset.disjoint_left.mp h01' (Finset.mem_toList.mp hx) (Finset.mem_toList.mp (hxy ▸ hy))⟩
    have hL23 : (L2' ++ L3).Nodup := List.nodup_append.mpr ⟨S2.nodup_toList, S3.nodup_toList,
      fun x hx y hy hxy => Finset.disjoint_left.mp h23' (Finset.mem_toList.mp hx) (Finset.mem_toList.mp (hxy ▸ hy))⟩
    have hLS : ((L0 ++ L1) ++ (L2' ++ L3)).Nodup := List.nodup_append.mpr ⟨hL01, hL23, fun x hx y hy hxy => by
      subst hxy; rcases List.mem_append.mp hx with h0 | h1 <;> rcases List.mem_append.mp hy with h2 | h3
      · exact Finset.disjoint_left.mp h02' (Finset.mem_toList.mp h0) (Finset.mem_toList.mp h2)
      · exact Finset.disjoint_left.mp h03' (Finset.mem_toList.mp h0) (Finset.mem_toList.mp h3)
      · exact Finset.disjoint_left.mp h12' (Finset.mem_toList.mp h1) (Finset.mem_toList.mp h2)
      · exact Finset.disjoint_left.mp h13' (Finset.mem_toList.mp h1) (Finset.mem_toList.mp h3)⟩
    have hHW : ([h₀.1, h₁.1, h₂.1, h₃.1] ++ [w01, w02, w12, w03]).Nodup := List.nodup_append.mpr
      ⟨by simp [hne01, hne02, hne03, hne12, hne13, hne23],
       by simp [hw01_02, hw01_12, hw01_03, hw02_12, hw02_03, hw12_03],
       fun x hx y hy hxy => by
         subst hxy
         have hxH : x ∈ highVerts G := by rw [hH_eq]; simpa using hx
         have hxL : x ∈ lowVerts G := by
           have : x ∈ lowVertsOf G 2 := by rw [hL2_eq]; simpa using hy
           exact mem_lowVerts.mpr (mem_lowVertsOf.mp this).1
         exact Finset.disjoint_left.mp disjoint_lowVerts_highVerts hxL hxH⟩
    have hEq : [h₀.1, h₁.1, h₂.1, h₃.1, w01, w02, w12, w03] ++ L0 ++ L1 ++ L2' ++ L3 =
        ([h₀.1, h₁.1, h₂.1, h₃.1] ++ [w01, w02, w12, w03]) ++ ((L0 ++ L1) ++ (L2' ++ L3)) := by
      simp [List.append_assoc]
    rw [hEq, List.nodup_append]
    refine ⟨hHW, hLS, fun x hx y hy hxy => ?_⟩
    subst hxy
    have hxS : x ∉ highVerts G ∧ x ∉ lowVertsOf G 2 := by
      have mem_in : x ∈ S0 ∨ x ∈ S1 ∨ x ∈ S2 ∨ x ∈ S3 := by
        rcases List.mem_append.mp hy with h01 | h23
        · rcases List.mem_append.mp h01 with h0 | h1
          · exact Or.inl (Finset.mem_toList.mp h0)
          · exact Or.inr (Or.inl (Finset.mem_toList.mp h1))
        · rcases List.mem_append.mp h23 with h2 | h3
          · exact Or.inr (Or.inr (Or.inl (Finset.mem_toList.mp h2)))
          · exact Or.inr (Or.inr (Or.inr (Finset.mem_toList.mp h3)))
      rcases mem_in with h | h | h | h
      · exact ⟨fun hh' => Finset.disjoint_left.mp disjoint_lowVerts_highVerts
            (hG.adj_high_mem_low h₀.2 ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp h).1)) hh',
          (Finset.mem_sdiff.mp h).2⟩
      · exact ⟨fun hh' => Finset.disjoint_left.mp disjoint_lowVerts_highVerts
            (hG.adj_high_mem_low h₁.2 ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp h).1)) hh',
          (Finset.mem_sdiff.mp h).2⟩
      · exact ⟨fun hh' => Finset.disjoint_left.mp disjoint_lowVerts_highVerts
            (hG.adj_high_mem_low h₂.2 ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp h).1)) hh',
          (Finset.mem_sdiff.mp h).2⟩
      · exact ⟨fun hh' => Finset.disjoint_left.mp disjoint_lowVerts_highVerts
            (hG.adj_high_mem_low h₃.2 ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp h).1)) hh',
          (Finset.mem_sdiff.mp h).2⟩
    rcases List.mem_append.mp hx with hh' | hw'
    · exact hxS.1 (by rw [hH_eq]; simpa using hh')
    · exact hxS.2 (by rw [hL2_eq]; simpa using hw')
  have hL_nd : L.Nodup := (List.Perm.nodup_iff hL_perm).mpr hbase_nd
  have hL_len : L.length = Fintype.card V := by
    rw [hL_perm.length_eq]
    simp only [List.length_append, List.length_cons, List.length_nil, hL0l, hL1l, hL2l, hL3l]
    rcases h1617 with h16 | h17
    · have hnp : ¬pos5 < 4 := h16_iff.mp h16
      have hne0 : pos5 ≠ 0 := by omega
      have hne1 : pos5 ≠ 1 := by omega
      have hne3 : pos5 ≠ 3 := by omega
      simp [h16, hne0, hne1, hne3]
    · have hp : pos5 < 4 := by by_contra hc; exact absurd (h16_iff.mpr hc) (by omega)
      have hcases : pos5 = 0 ∨ pos5 = 1 ∨ pos5 = 3 := by
        dsimp only [pos5] at hp ⊢; split_ifs at hp ⊢ <;> omega
      rcases hcases with h | h | h <;> simp [h17, h]
  let e := m17EquivOfPrefix L hL_nd
  have he_lt : ∀ (i : ℕ) (hi : i < Fintype.card V), e ⟨i, hi⟩ = L[i]'(by omega) := fun i hi =>
    m17EquivOfPrefix_lt L hL_nd (by omega) hi
  have hL_t0 : (L0.take 1).length = 1 := List.length_take_of_le (by rw [hL0l]; split_ifs <;> omega)
  have hL_t1 : (L1.take 2).length = 2 := List.length_take_of_le (by rw [hL1l]; split_ifs <;> omega)
  have hL_t3 : (L3.take 3).length = 3 := List.length_take_of_le (by rw [hL3l]; split_ifs <;> omega)
  have hdeg : ∀ i : Fin (Fintype.card V), G.degree (e i) = degOf (m17ExH4 pos5) i := by
    intro i; rw [degOf_h4_eval]
    have hL0 : L[0]'(by omega) = h₀.1 := by simp [L]
    have hL1 : L[1]'(by omega) = h₁.1 := by simp [L]
    have hL2 : L[2]'(by omega) = h₂.1 := by simp [L]
    have hL3 : L[3]'(by omega) = h₃.1 := by simp [L]
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceIte]; rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, he_lt 0 (by omega), hL0]; exact hd0_eq
    · simp only [hi0, ↓reduceIte]
      by_cases hi1 : i.1 = 1
      · simp only [hi1, ↓reduceIte]; rw [show i = ⟨1, by omega⟩ from Fin.ext hi1, he_lt 1 (by omega), hL1]; exact hd1_eq
      · simp only [hi1, ↓reduceIte]
        by_cases hi2 : i.1 = 2
        · simp only [hi2, ↓reduceIte]; rw [show i = ⟨2, by omega⟩ from Fin.ext hi2, he_lt 2 (by omega), hL2]; exact hd2_eq
        · simp only [hi2, ↓reduceIte]
          by_cases hi3 : i.1 = 3
          · simp only [hi3, ↓reduceIte]; rw [show i = ⟨3, by omega⟩ from Fin.ext hi3, he_lt 3 (by omega), hL3]; exact hd3_eq
          · simp only [hi3, ↓reduceIte]
            have hge := hG.min_deg (e i)
            by_contra h3
            have hm : e i ∈ highVerts G := mem_highVerts.mpr (by omega)
            rw [hH_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with hm | hm | hm | hm
            · exact hi0 (congrArg Fin.val (e.injective (hm.trans ((he_lt 0 (by omega)).trans hL0).symm)))
            · exact hi1 (congrArg Fin.val (e.injective (hm.trans ((he_lt 1 (by omega)).trans hL1).symm)))
            · exact hi2 (congrArg Fin.val (e.injective (hm.trans ((he_lt 2 (by omega)).trans hL2).symm)))
            · exact hi3 (congrArg Fin.val (e.injective (hm.trans ((he_lt 3 (by omega)).trans hL3).symm)))
  have hL16 : 16 ≤ L.length := by omega
  have hS0_mem : ∀ (k : ℕ) (hk : k < 1), L[8 + k]'(by omega) ∈ S0 := by
    intro k hk
    have hEq : L = [h₀.1, h₁.1, h₂.1, h₃.1, w01, w02, w12, w03] ++ (L0.take 1 ++ (L1.take 2 ++ (L2' ++ (L3.take 3 ++ ext)))) := by
      simp [L, List.append_assoc]
    have hget : L[8 + k]'(by omega) = (L0.take 1)[k]'(by omega) := by
      simp only [hEq]; rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp [hL_t0]; omega)]
      congr 1; simp
    rw [hget]; exact Finset.mem_toList.mp (List.mem_of_mem_take (List.getElem_mem _))
  have hS1_mem : ∀ (k : ℕ) (hk : k < 2), L[9 + k]'(by omega) ∈ S1 := by
    intro k hk
    have hpre : ([h₀.1, h₁.1, h₂.1, h₃.1, w01, w02, w12, w03] ++ L0.take 1).length = 9 := by simp [hL_t0]
    have hEq : L = ([h₀.1, h₁.1, h₂.1, h₃.1, w01, w02, w12, w03] ++ L0.take 1) ++ (L1.take 2 ++ (L2' ++ (L3.take 3 ++ ext))) := by
      simp [L, List.append_assoc]
    have hget : L[9 + k]'(by omega) = (L1.take 2)[k]'(by omega) := by
      simp only [hEq]; rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      congr 1; omega
    rw [hget]; exact Finset.mem_toList.mp (List.mem_of_mem_take (List.getElem_mem _))
  have hS2_mem : ∀ (k : ℕ) (hk : k < 2), L[11 + k]'(by omega) ∈ S2 := by
    intro k hk
    have hpre : ([h₀.1, h₁.1, h₂.1, h₃.1, w01, w02, w12, w03] ++ L0.take 1 ++ L1.take 2).length = 11 := by simp [hL_t0, hL_t1]
    have hEq : L = ([h₀.1, h₁.1, h₂.1, h₃.1, w01, w02, w12, w03] ++ L0.take 1 ++ L1.take 2) ++ (L2' ++ (L3.take 3 ++ ext)) := by
      simp [L, List.append_assoc]
    have hget : L[11 + k]'(by omega) = L2'[k]'(by omega) := by
      simp only [hEq]; rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      congr 1; omega
    rw [hget]; exact Finset.mem_toList.mp (List.getElem_mem _)
  have hS3_mem : ∀ (k : ℕ) (hk : k < 3), L[13 + k]'(by omega) ∈ S3 := by
    intro k hk
    have hpre : ([h₀.1, h₁.1, h₂.1, h₃.1, w01, w02, w12, w03] ++ L0.take 1 ++ L1.take 2 ++ L2').length = 13 := by
      simp [hL_t0, hL_t1, hL2l]
    have hEq : L = ([h₀.1, h₁.1, h₂.1, h₃.1, w01, w02, w12, w03] ++ L0.take 1 ++ L1.take 2 ++ L2') ++ (L3.take 3 ++ ext) := by
      simp [L, List.append_assoc]
    have hget : L[13 + k]'(by omega) = (L3.take 3)[k]'(by omega) := by
      simp only [hEq]; rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      congr 1; omega
    rw [hget]; exact Finset.mem_toList.mp (List.mem_of_mem_take (List.getElem_mem _))
  refine false_of_dd16Init e hdeg no4 no8 no16 ?_ (fun _ h => by simp at h) ?_
    (fun _ h => by simp at h) (refuted_h4 (Fintype.card V) pos5 hsp4)
  · intro p hp
    simp only [m17EdgesH4, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | h16
    all_goals try exact ⟨by omega, by omega⟩
    split_ifs at h16 with hlt
    · simp only [List.mem_singleton] at h16; subst h16
      have h17 : Fintype.card V = 17 := by rcases h1617 with h | h; exact absurd (h16_iff.mp h) (by omega); exact h
      exact ⟨by omega, by omega⟩
    · simp at h16
  · intro p hp h1 h2
    simp only [m17EdgesH4, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | h16
    · rw [he_lt 4 h1, he_lt 0 h2]; exact hw01_0
    · rw [he_lt 4 h1, he_lt 1 h2]; exact hw01_1
    · rw [he_lt 5 h1, he_lt 0 h2]; exact hw02_0
    · rw [he_lt 5 h1, he_lt 2 h2]; exact hw02_2'
    · rw [he_lt 6 h1, he_lt 1 h2]; exact hw12_1
    · rw [he_lt 6 h1, he_lt 2 h2]; exact hw12_2'
    · rw [he_lt 7 h1, he_lt 0 h2]; exact hw03_0
    · rw [he_lt 7 h1, he_lt 3 h2]; exact hw03_3
    · rw [he_lt 8 h1, he_lt 0 h2]; exact ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (hS0_mem 0 (by decide))).1).symm
    · rw [he_lt 9 h1, he_lt 1 h2]; exact ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (hS1_mem 0 (by decide))).1).symm
    · rw [he_lt 10 h1, he_lt 1 h2]; exact ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (hS1_mem 1 (by decide))).1).symm
    · rw [he_lt 11 h1, he_lt 2 h2]; exact ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (hS2_mem 0 (by decide))).1).symm
    · rw [he_lt 12 h1, he_lt 2 h2]; exact ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (hS2_mem 1 (by decide))).1).symm
    · rw [he_lt 13 h1, he_lt 3 h2]; exact ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (hS3_mem 0 (by decide))).1).symm
    · rw [he_lt 14 h1, he_lt 3 h2]; exact ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (hS3_mem 1 (by decide))).1).symm
    · rw [he_lt 15 h1, he_lt 3 h2]; exact ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (hS3_mem 2 (by decide))).1).symm
    · split_ifs at h16 with hlt
      · simp only [List.mem_singleton] at h16; subst h16
        have hpre : ([h₀.1, h₁.1, h₂.1, h₃.1, w01, w02, w12, w03] ++ L0.take 1 ++ L1.take 2 ++ L2' ++ L3.take 3).length = 16 := by
          simp [hL_t0, hL_t1, hL2l, hL_t3]
        have hL16 : L[16]'(by omega) = ext[0]'(by
            have hcases : pos5 = 0 ∨ pos5 = 1 ∨ pos5 = 3 := by dsimp only [pos5] at hlt ⊢; split_ifs at hlt ⊢ <;> omega
            rcases hcases with h | h | h <;> simp [ext, h]) := by
          dsimp only [L]; rw [List.getElem_append_right (by omega)]; simp only [hpre, Nat.sub_self]
        rw [he_lt 16 h1, he_lt pos5 h2, hL16]
        have hcases : pos5 = 0 ∨ pos5 = 1 ∨ pos5 = 3 := by dsimp only [pos5] at hlt ⊢; split_ifs at hlt ⊢ <;> omega
        rcases hcases with h | h | h
        · simp only [h, ext, ↓reduceDIte, List.getElem_cons_zero]
          have hm : L0[1]'(by rw [hL0l, h]; decide) ∈ S0 := Finset.mem_toList.mp (List.getElem_mem _)
          exact ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hm).1).symm
        · simp only [h, ext, show (1 : ℕ) ≠ 0 by decide, ↓reduceDIte, List.getElem_cons_zero]
          have hm : L1[2]'(by rw [hL1l, h]; decide) ∈ S1 := Finset.mem_toList.mp (List.getElem_mem _)
          exact ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hm).1).symm
        · simp only [h, ext, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, ↓reduceDIte, List.getElem_cons_zero]
          have hm : L3[3]'(by rw [hL3l, h]; decide) ∈ S3 := Finset.mem_toList.mp (List.getElem_mem _)
          exact ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hm).1).symm
      · simp at h16

end CaseH4

end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Markstrom17
