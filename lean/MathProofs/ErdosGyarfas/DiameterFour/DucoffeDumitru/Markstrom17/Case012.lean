import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Markstrom17.Helpers
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Markstrom17.All

/-!
# Markström's theorem (`n ∈ {16, 17}`), regimes `h ∈ {0, 1, 2}`
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Markstrom17

open SimpleGraph Finset Completion
open Royle15 (ddEdgesH1 ddEdgesH3 ddMEdgesH3)

universe u

section Normalizers012

/-! #### `h = 0` normalizers (`n = 16`, triangle and triangle-free) -/

private def caseH0T1 (a : ℕ) : ℕ := if a < 8 then 0 else 1

private def permH0T1 (a b : ℕ) (x : ℕ) : ℕ :=
  let s1 := if a == 7 then swap2 6 7 else id
  let front := if a < 8 then [b] else [a, b]
  permSuffix 8 16 front (s1 x)

private def checkH0T1 : Bool :=
  (List.range 16).all fun a =>
    (List.range 16).all fun b =>
      if 6 ≤ a && a < b && !(a == 6 && b == 7) then
        let c := caseH0T1 a
        let f := permH0T1 a b
        specsH0.contains c && isPermOn 16 f &&
        (m17EdgesH0 c).all (fun p => decide (p.1 < 16 ∧ p.2 < 16)) &&
        mapsEdges f (m17EdgesH0 c) (ddEdgesH1 3 1 ++ [(4, a), (4, b)]) &&
        mapsEdges f (m17NonEdgesH0 c) []
      else true

private theorem checkH0T1_eq_true : checkH0T1 = true := by decide +kernel

private def normBranchH0TF (a b : ℕ) (x : ℕ) : ℕ :=
  let s1 :=
    if a == 6 then id
    else if a == 7 then swap2 6 7
    else if a == 8 then fun y => swap2 2 3 (swap2 6 8 (swap2 7 9 y))
    else if a == 9 then fun y => swap2 2 3 (swap2 6 9 (swap2 7 8 y))
    else id
  let s2 := if b < 10 && s1 9 == b then swap2 8 9 else id
  s1 (s2 x)

private def caseH0TF1 (b : ℕ) : ℕ := if b < 10 then 2 else 3

private def permH0TF1 (a b : ℕ) (x : ℕ) : ℕ :=
  let front := if 10 ≤ b then [b] else []
  permSuffix 10 16 front (normBranchH0TF a b x)

private def checkH0TF1 : Bool :=
  (List.range 10).all fun a =>
    (List.range 16).all fun b =>
      if 6 ≤ a && a < b && !(a == 6 && b == 7) && !(a == 8 && b == 9) then
        let c := caseH0TF1 b
        let f := permH0TF1 a b
        specsH0.contains c && isPermOn 16 f &&
        (m17EdgesH0 c).all (fun p => decide (p.1 < 16 ∧ p.2 < 16)) &&
        (m17NonEdgesH0 c).all (fun p => decide (p.1 < 16 ∧ p.2 < 16)) &&
        mapsEdges f (m17EdgesH0 c) (ddEdgesH1 3 0 ++ [(4, a), (4, b)]) &&
        mapsEdges f (m17NonEdgesH0 c) (m17NonEdgesH0 2)
      else true

private theorem checkH0TF1_eq_true : checkH0TF1 = true := by decide +kernel

private def caseH0TF2 (c' d' : ℕ) : ℕ :=
  if d' < 10 then 4 else if c' < 10 then 5 else 6

private def permH0TF2 (a b c' d' : ℕ) (x : ℕ) : ℕ :=
  let front := [a, b] ++ ([c', d'].filter (fun y => 10 ≤ y))
  let lo := if c' < 10 then normBranchH0TF c' d' x else x
  permSuffix 10 16 front lo

private def checkH0TF2 : Bool :=
  ([10, 11, 12, 13, 14, 15] : List ℕ).all fun a =>
    ([10, 11, 12, 13, 14, 15] : List ℕ).all fun b =>
      if a < b then
        (List.range 16).all fun c' =>
          (List.range 16).all fun d' =>
            if 6 ≤ c' && c' < d' && !(c' == 6 && d' == 7) && !(c' == 8 && d' == 9) &&
               c' != a && c' != b && d' != a && d' != b then
              let c := caseH0TF2 c' d'
              let f := permH0TF2 a b c' d'
              specsH0.contains c && isPermOn 16 f &&
              (m17EdgesH0 c).all (fun p => decide (p.1 < 16 ∧ p.2 < 16)) &&
              (m17NonEdgesH0 c).all (fun p => decide (p.1 < 16 ∧ p.2 < 16)) &&
              mapsEdges f (m17EdgesH0 c) (ddEdgesH1 3 0 ++ [(4, a), (4, b), (5, c'), (5, d')]) &&
              mapsEdges f (m17NonEdgesH0 c) (m17NonEdgesH0 2)
            else true
      else true

private theorem checkH0TF2_eq_true : checkH0TF2 = true := by decide +kernel

/-! #### `h = 1` (`n = 17, D = 4`) normalizers -/

private def swapBr3 (u v : ℕ) (x : ℕ) : ℕ :=
  if u == v then x
  else swap2 u v (swap2 (2 * u + 3) (2 * v + 3) (swap2 (2 * u + 4) (2 * v + 4) x))

private def subH1T0 (a b : ℕ) : ℕ :=
  if a == 6 then (if b < 13 then 1 else 2)
  else if b < 13 then 3
  else if a < 13 then 4
  else 5

private def permH1T0 (a b : ℕ) (x : ℕ) : ℕ :=
  let lo :=
    if a == 6 then
      if b < 13 then
        let br := (b - 3) / 2
        let s1 := swapBr3 2 br
        let s2 := if s1 8 == b then swap2 7 8 else id
        s1 (s2 x)
      else x
    else if a < 13 then
      let brA := (a - 3) / 2
      let s1 := swapBr3 2 brA
      let s2 := if s1 8 == a then swap2 7 8 else id
      let g1 := fun y => s1 (s2 y)
      if b < 13 then
        let s3 := if g1 11 == b || g1 12 == b then swapBr3 3 4 else id
        let g2 := fun y => g1 (s3 y)
        let s4 := if g2 10 == b then swap2 9 10 else id
        g2 (s4 x)
      else g1 x
    else x
  let front := [a, b].filter (fun y => 13 ≤ y)
  permSuffix 13 17 front lo

private def checkH1T0 : Bool :=
  (List.range 17).all fun a =>
    (List.range 17).all fun b =>
      if 6 ≤ a && a < b && !(a == 7 && b == 8) && !(a == 9 && b == 10) && !(a == 11 && b == 12) then
        let s := subH1T0 a b
        let f := permH1T0 a b
        specsH1.contains (17, 4, 0, s) && isPermOn 17 f && decide (f 0 = 0) &&
        (m17EdgesH1 4 0 s).all (fun p => decide (p.1 < 17 ∧ p.2 < 17)) &&
        mapsEdges f (m17EdgesH1 4 0 s) (ddEdgesH1 4 0 ++ [(5, a), (5, b)])
      else true

private theorem checkH1T0_eq_true : checkH1T0 = true := by decide +kernel

private def subH1T1 (a b : ℕ) : ℕ :=
  if b < 11 then 1 else if a < 11 then 2 else 3

private def permH1T1 (a b : ℕ) (x : ℕ) : ℕ :=
  let lo :=
    if a < 11 then
      let s1 := if 9 ≤ a then fun y => swap2 3 4 (swap2 7 9 (swap2 8 10 y)) else id
      let s2 := if s1 8 == a then swap2 7 8 else id
      let g1 := fun y => s1 (s2 y)
      let s3 := if b < 11 && g1 10 == b then swap2 9 10 else id
      g1 (s3 x)
    else x
  let front := [a, b].filter (fun y => 11 ≤ y)
  permSuffix 11 17 front lo

private def checkH1T1 : Bool :=
  (List.range 17).all fun a =>
    (List.range 17).all fun b =>
      if 7 ≤ a && a < b && !(a == 7 && b == 8) && !(a == 9 && b == 10) then
        let s := subH1T1 a b
        let f := permH1T1 a b
        specsH1.contains (17, 4, 1, s) && isPermOn 17 f && decide (f 0 = 0) &&
        (m17EdgesH1 4 1 s).all (fun p => decide (p.1 < 17 ∧ p.2 < 17)) &&
        mapsEdges f (m17EdgesH1 4 1 s) (ddEdgesH1 4 1 ++ [(5, a), (5, b)])
      else true

private theorem checkH1T1_eq_true : checkH1T1 = true := by decide +kernel

private def subH1T2a (a : ℕ) : ℕ := if a < 9 then 3 else 4

private def permH1T2 (a b : ℕ) (x : ℕ) : ℕ :=
  let lo := if a == 8 then swap2 3 4 (swap2 7 8 x) else x
  let front := [a, b].filter (fun y => 9 ≤ y)
  permSuffix 9 17 front lo

private def checkH1T2a : Bool :=
  (List.range 17).all fun a =>
    (List.range 17).all fun b =>
      if 7 ≤ a && a < b && !(a == 7 && b == 8) then
        let s := subH1T2a a
        let f := permH1T2 a b
        specsH1.contains (17, 4, 2, s) && isPermOn 17 f && decide (f 0 = 0) &&
        (m17EdgesH1 4 2 s).all (fun p => decide (p.1 < 17 ∧ p.2 < 17)) &&
        mapsEdges f (m17EdgesH1 4 2 s) (ddEdgesH1 4 2 ++ [(5, a), (5, b)])
      else true

private theorem checkH1T2a_eq_true : checkH1T2a = true := by decide +kernel

private def subH1T2b (c' : ℕ) : ℕ := if c' < 9 then 1 else 2

private def checkH1T2b : Bool :=
  (List.range 17).all fun c' =>
    (List.range 17).all fun d' =>
      if 7 ≤ c' && c' < d' && !(c' == 7 && d' == 8) then
        let s := subH1T2b c'
        let f := permH1T2 c' d'
        specsH1.contains (17, 4, 2, s) && isPermOn 17 f && decide (f 0 = 0) &&
        (m17EdgesH1 4 2 s).all (fun p => decide (p.1 < 17 ∧ p.2 < 17)) &&
        mapsEdges f (m17EdgesH1 4 2 s) (ddEdgesH1 4 2 ++ [(5, 7), (5, 8), (6, c'), (6, d')])
      else true

private theorem checkH1T2b_eq_true : checkH1T2b = true := by decide +kernel

private def checkSpecsH1 : Bool :=
  ([16, 17] : List ℕ).all fun n =>
    ([5, 6, 7, 8] : List ℕ).all fun D =>
      ([0, 1, 2, 3, 4] : List ℕ).all fun t =>
        if 1 + 2 * D ≤ n && (3 * (n - 1) + D) % 2 == 0 &&
           (D % 2 == 0 || 2 + 2 * D ≤ n) && 2 * t ≤ D && 1 + 3 * D - 2 * t ≤ n then
          specsH1.contains (n, D, t, 0)
        else true

private theorem checkSpecsH1_eq_true : checkSpecsH1 = true := by decide +kernel

/-! #### `h = 2` (`B₂(0)`-anchored) normalizer -/

private def modeOfH2 (D0 t0 u : ℕ) : ℕ :=
  if 1 + 3 * D0 - 2 * t0 ≤ u then 0
  else if u < D0 + 1 + 2 * t0 then 1
  else 2

private def permH2 (D0 t0 u : ℕ) (x : ℕ) : ℕ :=
  let b2 := 1 + 3 * D0 - 2 * t0
  if b2 ≤ u then
    swap2 u b2 x
  else if u < D0 + 1 + 2 * t0 then
    let i := u - (D0 + 1)
    let k := i / 2
    let r := i % 2
    let x1 := if r == 0 then x else swap2 1 2 (swap2 (D0 + 1) (D0 + 2) x)
    if k == 0 then x1
    else swap2 1 (2 * k + 1) (swap2 2 (2 * k + 2)
      (swap2 (D0 + 1) (D0 + 2 * k + 1) (swap2 (D0 + 2) (D0 + 2 * k + 2) x1)))
  else
    let d := u - (D0 + 1 + 2 * t0)
    let j := d / 2
    let r := d % 2
    let x1 := if r == 0 then x else swap2 (D0 + 1 + 2 * t0) (D0 + 2 + 2 * t0) x
    if j == 0 then x1
    else swap2 (2 * t0 + 1) (2 * t0 + 1 + j)
      (swap2 (D0 + 1 + 2 * t0) (D0 + 1 + 2 * t0 + 2 * j)
        (swap2 (D0 + 2 + 2 * t0) (D0 + 2 + 2 * t0 + 2 * j) x1))

private def checkPermH2All : Bool :=
  ([16, 17] : List ℕ).all fun n =>
    ([4, 5, 6, 7, 8] : List ℕ).all fun D0 =>
      ([0, 1, 2, 3, 4] : List ℕ).all fun t0 =>
        if 2 * t0 ≤ D0 && 1 + 3 * D0 - 2 * t0 ≤ n then
          (List.range n).all fun u =>
            if D0 + 1 ≤ u then
              let f := permH2 D0 t0 u
              let m := modeOfH2 D0 t0 u
              isPermOn n f && decide (f 0 = 0) &&
              decide (f (m17High2 D0 t0 m) = u) &&
              decide (m17High2 D0 t0 m ≠ 0) &&
              mapsEdges f (ddEdgesH1 D0 t0) (ddEdgesH1 D0 t0)
            else true
        else true

private theorem checkPermH2All_eq_true : checkPermH2All = true := by decide +kernel

private def checkSpecsH2 : Bool :=
  ([16, 17] : List ℕ).all fun n =>
    ([4, 5, 6, 7, 8] : List ℕ).all fun D0 =>
      ([4, 5, 6, 7, 8] : List ℕ).all fun D1 =>
        ([0, 1, 2, 3, 4] : List ℕ).all fun t0 =>
          ([0, 1, 2] : List ℕ).all fun mode =>
            if D1 ≤ D0 && 1 + 2 * D0 ≤ n && 1 + 2 * D1 ≤ n &&
               (D0 % 2 == 0 || 2 + 2 * D0 ≤ n) && (D1 % 2 == 0 || 2 + 2 * D1 ≤ n) &&
               (3 * (n - 2) + D0 + D1) % 2 == 0 && 2 * t0 ≤ D0 && 1 + 3 * D0 - 2 * t0 ≤ n &&
               ((mode == 0 && 1 + 3 * D0 - 2 * t0 < n) ||
                (mode == 1 && 1 ≤ t0) ||
                (mode == 2 && 2 * t0 < D0)) then
              specsH2.contains (n, D0, D1, t0, mode)
            else true

private theorem checkSpecsH2_eq_true : checkSpecsH2 = true := by decide +kernel


end Normalizers012

/-! ### Case `h = 0` (`n = 16`, cubic) -/

section CaseH0

theorem false_of_h0 {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    (h1617 : Fintype.card V = 16 ∨ Fintype.card V = 17)
    (hh : #(highVerts G) = 0) : False := by
  have no4 : ¬HasCycleOfLength G 4 := fun h => hG.no_dyadic h.hasDyadicCycle_of_four
  have no8 : ¬HasCycleOfLength G 8 := fun h => hG.no_dyadic h.hasDyadicCycle_of_eight
  have no16 : ¬HasCycleOfLength G 16 := fun h => hG.no_dyadic ⟨4, by simpa using h⟩
  have hcubic : ∀ v : V, G.degree v = 3 := fun v => by
    have hge := hG.min_deg v
    by_contra hne
    have hvH : v ∈ highVerts G := mem_highVerts.mpr (by omega)
    have hpos := Finset.card_pos.mpr ⟨v, hvH⟩; omega
  have hev := m17_handshaking_high_low hG.min_deg
  rw [Finset.card_eq_zero.mp hh, Finset.sum_empty, Finset.card_empty] at hev
  obtain ⟨m, hm⟩ := hev
  have hcard : Fintype.card V = 16 := by omega
  by_cases htri : ∃ v₀ v₁ v₂ : V, G.Adj v₀ v₁ ∧ G.Adj v₀ v₂ ∧ G.Adj v₁ v₂
  · -- Triangle case: root at v₀, giving t = 1 and B₂(v₀) = ddEdgesH1 3 1
    obtain ⟨v₀, v₁, v₂, h01, h02, h12⟩ := htri
    obtain ⟨t, e0, ht, _, hmat, _, _, hE0⟩ :=
      m17_exists_star_outside_equiv hG.min_deg no4 v₀ (fun u _ => hcubic u)
    rw [hcubic v₀] at ht hE0
    have hpos : 0 < #(matchedNbrs G v₀) := Finset.card_pos.mpr
      ⟨v₁, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr h01, v₂,
        (G.mem_neighborFinset _ _).mpr h02, h12⟩⟩
    have ht1 : t = 1 := by omega
    subst ht1
    let e : Fin 16 ≃ V := (Fin.castOrderIso hcard.symm).toEquiv.trans e0
    have he_adj : ∀ (p : ℕ × ℕ), p ∈ ddEdgesH1 3 1 → ∀ (h1 : p.1 < 16) (h2 : p.2 < 16),
        G.Adj (e ⟨p.1, h1⟩) (e ⟨p.2, h2⟩) := fun p hp h1 h2 =>
      hE0 p hp (by omega) (by omega)
    have e01 : G.Adj (e ⟨0, by decide⟩) (e ⟨1, by decide⟩) := he_adj (0, 1) (by decide) _ _
    have e02 : G.Adj (e ⟨0, by decide⟩) (e ⟨2, by decide⟩) := he_adj (0, 2) (by decide) _ _
    have e03 : G.Adj (e ⟨0, by decide⟩) (e ⟨3, by decide⟩) := he_adj (0, 3) (by decide) _ _
    have e12 : G.Adj (e ⟨1, by decide⟩) (e ⟨2, by decide⟩) := he_adj (1, 2) (by decide) _ _
    have e14 : G.Adj (e ⟨1, by decide⟩) (e ⟨4, by decide⟩) := he_adj (1, 4) (by decide) _ _
    have e25 : G.Adj (e ⟨2, by decide⟩) (e ⟨5, by decide⟩) := he_adj (2, 5) (by decide) _ _
    have e36 : G.Adj (e ⟨3, by decide⟩) (e ⟨6, by decide⟩) := he_adj (3, 6) (by decide) _ _
    have e37 : G.Adj (e ⟨3, by decide⟩) (e ⟨7, by decide⟩) := he_adj (3, 7) (by decide) _ _
    obtain ⟨a, b, hab, ha1, hb1, h4a, h4b⟩ :=
      pick_two_other_idx e (u := ⟨4, by decide⟩) (p := ⟨1, by decide⟩) (hcubic _) e14.symm
    have h4_ge6 : ∀ x : Fin 16, G.Adj (e ⟨4, by decide⟩) (e x) → x ≠ ⟨1, by decide⟩ → 6 ≤ x.1 := by
      intro x h4x hx1
      by_contra hlt
      have hcases : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 ∨ x.1 = 4 ∨ x.1 = 5 := by omega
      rcases hcases with hx | hx | hx | hx | hx | hx
      · have hxe : x = ⟨0, by decide⟩ := Fin.ext hx; subst hxe
        exact not_adj_zero_of_gt e (D := 3) (by decide) (hcubic _)
          (fun i => by fin_cases i <;> assumption) (k := ⟨4, by decide⟩) (by decide) h4x.symm
      · exact hx1 (Fin.ext hx)
      · have hxe : x = ⟨2, by decide⟩ := Fin.ext hx; subst hxe
        exact no4 (hasCycleOfLength_four e01 e14 h4x e02.symm
          (fun h => by have hval := congrArg Fin.val (e.injective h); dsimp at hval; omega)
          (fun h => by have hval := congrArg Fin.val (e.injective h); dsimp at hval; omega))
      · have hxe : x = ⟨3, by decide⟩ := Fin.ext hx; subst hxe
        exact no4 (hasCycleOfLength_four e01 e14 h4x e03.symm
          (fun h => by have hval := congrArg Fin.val (e.injective h); dsimp at hval; omega)
          (fun h => by have hval := congrArg Fin.val (e.injective h); dsimp at hval; omega))
      · exact h4x.ne (congrArg e (Fin.ext hx.symm))
      · have hxe : x = ⟨5, by decide⟩ := Fin.ext hx; subst hxe
        exact no4 (hasCycleOfLength_four e12 e25 h4x.symm e14.symm
          (fun h => by have hval := congrArg Fin.val (e.injective h); dsimp at hval; omega)
          (fun h => by have hval := congrArg Fin.val (e.injective h); dsimp at hval; omega))
    have ha6 : 6 ≤ a.1 := h4_ge6 a h4a ha1
    have hnot67 : ¬(a.1 = 6 ∧ b.1 = 7) := by
      rintro ⟨ha', hb'⟩
      have hae : a = ⟨6, by decide⟩ := Fin.ext ha'; subst hae
      have hbe : b = ⟨7, by decide⟩ := Fin.ext hb'; subst hbe
      exact no4 (hasCycleOfLength_four e36 h4a.symm h4b e37.symm
        (fun h => by have hval := congrArg Fin.val (e.injective h); dsimp at hval; omega)
        (fun h => by have hval := congrArg Fin.val (e.injective h); dsimp at hval; omega))
    have hall := checkH0T1_eq_true
    simp only [checkH0T1, List.all_eq_true] at hall
    have hchk := hall a.1 (List.mem_range.mpr a.2) b.1 (List.mem_range.mpr b.2)
    have hcond : (decide (6 ≤ a.1) && decide (a.1 < b.1) && !(a.1 == 6 && b.1 == 7)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
        beq_eq_false_iff_ne]
      refine ⟨⟨ha6, hab⟩, ?_⟩
      by_contra hc; push Not at hc; exact hnot67 hc
    simp only [hcond, ↓reduceIte] at hchk
    simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨hsp, hperm⟩, hEr⟩, hmapE⟩, hmapN⟩ := hchk
    refine false_of_reindex e (permH0T1 a.1 b.1) hperm hmapE hmapN
      (fun _ => by rw [hcubic]; rfl) no4 no8 no16 hEr
      (fun p hp => by unfold caseH0T1 at hp; split_ifs at hp <;> simp [m17NonEdgesH0] at hp)
      (fun p hp h1 h2 => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with h | rfl | rfl
        · exact he_adj p h h1 h2
        · exact h4a
        · exact h4b)
      (fun _ h => by simp at h)
      (refuted_h0 (caseH0T1 a.1) hsp)
  · -- Globally triangle-free case: root at any v₀, giving t = 0 and B₂(v₀) = ddEdgesH1 3 0
    push Not at htri
    obtain ⟨v₀⟩ := hG.nonempty
    obtain ⟨t, e0, ht, _, hmat, _, _, hE0⟩ :=
      m17_exists_star_outside_equiv hG.min_deg no4 v₀ (fun u _ => hcubic u)
    rw [hcubic v₀] at ht hE0
    have ht0 : t = 0 := by
      by_contra hne
      have hpos : 0 < #(matchedNbrs G v₀) := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      obtain ⟨hxN, y, hyN, hxy⟩ := Finset.mem_filter.mp hx
      exact htri v₀ x y ((G.mem_neighborFinset _ _).mp hxN) ((G.mem_neighborFinset _ _).mp hyN) hxy
    subst ht0
    let e : Fin 16 ≃ V := (Fin.castOrderIso hcard.symm).toEquiv.trans e0
    have he_adj : ∀ (p : ℕ × ℕ), p ∈ ddEdgesH1 3 0 → ∀ (h1 : p.1 < 16) (h2 : p.2 < 16),
        G.Adj (e ⟨p.1, h1⟩) (e ⟨p.2, h2⟩) := fun p hp h1 h2 =>
      hE0 p hp (by omega) (by omega)
    have e01 : G.Adj (e ⟨0, by decide⟩) (e ⟨1, by decide⟩) := he_adj (0, 1) (by decide) _ _
    have e02 : G.Adj (e ⟨0, by decide⟩) (e ⟨2, by decide⟩) := he_adj (0, 2) (by decide) _ _
    have e03 : G.Adj (e ⟨0, by decide⟩) (e ⟨3, by decide⟩) := he_adj (0, 3) (by decide) _ _
    have e14 : G.Adj (e ⟨1, by decide⟩) (e ⟨4, by decide⟩) := he_adj (1, 4) (by decide) _ _
    have e15 : G.Adj (e ⟨1, by decide⟩) (e ⟨5, by decide⟩) := he_adj (1, 5) (by decide) _ _
    have e26 : G.Adj (e ⟨2, by decide⟩) (e ⟨6, by decide⟩) := he_adj (2, 6) (by decide) _ _
    have e27 : G.Adj (e ⟨2, by decide⟩) (e ⟨7, by decide⟩) := he_adj (2, 7) (by decide) _ _
    have e38 : G.Adj (e ⟨3, by decide⟩) (e ⟨8, by decide⟩) := he_adj (3, 8) (by decide) _ _
    have e39 : G.Adj (e ⟨3, by decide⟩) (e ⟨9, by decide⟩) := he_adj (3, 9) (by decide) _ _
    have hNonTF : ∀ p ∈ m17NonEdgesH0 2, ∀ (h1 : p.1 < 16) (h2 : p.2 < 16),
        ¬G.Adj (e ⟨p.1, h1⟩) (e ⟨p.2, h2⟩) := fun p hp _ _ => by
      simp only [m17NonEdgesH0, show 2 ≤ 2 from le_rfl, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact htri _ _ _ e01 e02
      · exact htri _ _ _ e01 e03
      · exact htri _ _ _ e02 e03
      · exact htri _ _ _ e14 e15
      · exact htri _ _ _ e26 e27
      · exact htri _ _ _ e38 e39
    have h45_ge6 : ∀ (u : Fin 16), (u = ⟨4, by decide⟩ ∨ u = ⟨5, by decide⟩) →
        ∀ x : Fin 16, G.Adj (e u) (e x) → x ≠ ⟨1, by decide⟩ → 6 ≤ x.1 := by
      intro u hu x hux hx1
      have h1u : G.Adj (e ⟨1, by decide⟩) (e u) := by rcases hu with rfl | rfl; exact e14; exact e15
      by_contra hlt
      have hcases : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 ∨ x.1 = 4 ∨ x.1 = 5 := by omega
      rcases hcases with hx | hx | hx | hx | hx | hx
      · have hxe : x = ⟨0, by decide⟩ := Fin.ext hx; subst hxe
        exact htri _ _ _ e01.symm h1u hux.symm
      · exact hx1 (Fin.ext hx)
      · have hxe : x = ⟨2, by decide⟩ := Fin.ext hx; subst hxe
        exact no4 (hasCycleOfLength_four e01 h1u hux e02.symm
          (fun h => by have hval := congrArg Fin.val (e.injective h); rcases hu with rfl | rfl <;> (dsimp at hval; omega))
          (fun h => by have hval := congrArg Fin.val (e.injective h); dsimp at hval; omega))
      · have hxe : x = ⟨3, by decide⟩ := Fin.ext hx; subst hxe
        exact no4 (hasCycleOfLength_four e01 h1u hux e03.symm
          (fun h => by have hval := congrArg Fin.val (e.injective h); rcases hu with rfl | rfl <;> (dsimp at hval; omega))
          (fun h => by have hval := congrArg Fin.val (e.injective h); dsimp at hval; omega))
      · have hxe : x = ⟨4, by decide⟩ := Fin.ext hx; subst hxe
        rcases hu with rfl | rfl
        · exact hux.ne rfl
        · exact htri _ _ _ e15 e14 hux
      · have hxe : x = ⟨5, by decide⟩ := Fin.ext hx; subst hxe
        rcases hu with rfl | rfl
        · exact htri _ _ _ e14 e15 hux
        · exact hux.ne rfl
    have hnot_pairs : ∀ (u a b : Fin 16), (u = ⟨4, by decide⟩ ∨ u = ⟨5, by decide⟩) →
        G.Adj (e u) (e a) → G.Adj (e u) (e b) →
        ¬(a.1 = 6 ∧ b.1 = 7) ∧ ¬(a.1 = 8 ∧ b.1 = 9) := by
      intro u a b hu hua hub
      constructor
      · rintro ⟨ha', hb'⟩
        have hae : a = ⟨6, by decide⟩ := Fin.ext ha'; subst hae
        have hbe : b = ⟨7, by decide⟩ := Fin.ext hb'; subst hbe
        exact no4 (hasCycleOfLength_four e26 hua.symm hub e27.symm
          (fun h => by have hval := congrArg Fin.val (e.injective h); rcases hu with rfl | rfl <;> (dsimp at hval; omega))
          (fun h => by have hval := congrArg Fin.val (e.injective h); dsimp at hval; omega))
      · rintro ⟨ha', hb'⟩
        have hae : a = ⟨8, by decide⟩ := Fin.ext ha'; subst hae
        have hbe : b = ⟨9, by decide⟩ := Fin.ext hb'; subst hbe
        exact no4 (hasCycleOfLength_four e38 hua.symm hub e39.symm
          (fun h => by have hval := congrArg Fin.val (e.injective h); rcases hu with rfl | rfl <;> (dsimp at hval; omega))
          (fun h => by have hval := congrArg Fin.val (e.injective h); dsimp at hval; omega))
    obtain ⟨a, b, hab, ha1, hb1, h4a, h4b⟩ :=
      pick_two_other_idx e (u := ⟨4, by decide⟩) (p := ⟨1, by decide⟩) (hcubic _) e14.symm
    have ha6 : 6 ≤ a.1 := h45_ge6 ⟨4, by decide⟩ (Or.inl rfl) a h4a ha1
    obtain ⟨h4_67, h4_89⟩ := hnot_pairs ⟨4, by decide⟩ a b (Or.inl rfl) h4a h4b
    by_cases ha10 : a.1 < 10
    · have hall := checkH0TF1_eq_true
      simp only [checkH0TF1, List.all_eq_true] at hall
      have hchk := hall a.1 (List.mem_range.mpr ha10) b.1 (List.mem_range.mpr b.2)
      have hcond : (decide (6 ≤ a.1) && decide (a.1 < b.1) && !(a.1 == 6 && b.1 == 7) &&
          !(a.1 == 8 && b.1 == 9)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
          beq_eq_false_iff_ne]
        refine ⟨⟨⟨ha6, hab⟩, ?_⟩, ?_⟩
        · by_contra hc; push Not at hc; exact h4_67 hc
        · by_contra hc; push Not at hc; exact h4_89 hc
      simp only [hcond, ↓reduceIte] at hchk
      simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨⟨⟨hsp, hperm⟩, hEr⟩, hNr⟩, hmapE⟩, hmapN⟩ := hchk
      refine false_of_reindex e (permH0TF1 a.1 b.1) hperm hmapE hmapN
        (fun _ => by rw [hcubic]; rfl) no4 no8 no16 hEr hNr
        (fun p hp h1 h2 => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with h | rfl | rfl
          · exact he_adj p h h1 h2
          · exact h4a
          · exact h4b)
        hNonTF (refuted_h0 (caseH0TF1 b.1) hsp)
    · -- 10 ≤ a < b < 16; also inspect N(e 5) \ {e 1} = {c', d'}
      obtain ⟨c', d', hcd, hc1, hd1, h5c, h5d⟩ :=
        pick_two_other_idx e (u := ⟨5, by decide⟩) (p := ⟨1, by decide⟩) (hcubic _) e15.symm
      have hc6 : 6 ≤ c'.1 := h45_ge6 ⟨5, by decide⟩ (Or.inr rfl) c' h5c hc1
      obtain ⟨h5_67, h5_89⟩ := hnot_pairs ⟨5, by decide⟩ c' d' (Or.inr rfl) h5c h5d
      have h5_ne_ab : ∀ x : Fin 16, G.Adj (e ⟨5, by decide⟩) (e x) → x.1 ≠ a.1 ∧ x.1 ≠ b.1 := by
        intro x h5x
        constructor
        · intro h; have hxe : x = a := Fin.ext h; subst hxe
          exact no4 (hasCycleOfLength_four e14 h4a h5x.symm e15.symm
            (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega)
            (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega))
        · intro h; have hxe : x = b := Fin.ext h; subst hxe
          exact no4 (hasCycleOfLength_four e14 h4b h5x.symm e15.symm
            (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega)
            (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega))
      obtain ⟨hca, hcb⟩ := h5_ne_ab c' h5c
      obtain ⟨hda, hdb⟩ := h5_ne_ab d' h5d
      have ha_m : a.1 ∈ ([10, 11, 12, 13, 14, 15] : List ℕ) := by
        rcases (show a.1 = 10 ∨ a.1 = 11 ∨ a.1 = 12 ∨ a.1 = 13 ∨ a.1 = 14 ∨ a.1 = 15 by omega) with
          h | h | h | h | h | h <;> simp [h]
      have hb_m : b.1 ∈ ([10, 11, 12, 13, 14, 15] : List ℕ) := by
        rcases (show b.1 = 10 ∨ b.1 = 11 ∨ b.1 = 12 ∨ b.1 = 13 ∨ b.1 = 14 ∨ b.1 = 15 by omega) with
          h | h | h | h | h | h <;> simp [h]
      have hall := checkH0TF2_eq_true
      simp only [checkH0TF2, List.all_eq_true] at hall
      have h1 := hall a.1 ha_m b.1 hb_m
      simp only [hab, ↓reduceIte] at h1
      simp only [List.all_eq_true] at h1
      have hchk := h1 c'.1 (List.mem_range.mpr c'.2) d'.1 (List.mem_range.mpr d'.2)
      have hcond : (decide (6 ≤ c'.1) && decide (c'.1 < d'.1) && !(c'.1 == 6 && d'.1 == 7) &&
          !(c'.1 == 8 && d'.1 == 9) && (c'.1 != a.1) && (c'.1 != b.1) && (d'.1 != a.1) &&
          (d'.1 != b.1)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
          beq_eq_false_iff_ne, bne_iff_ne]
        refine ⟨⟨⟨⟨⟨⟨⟨hc6, hcd⟩, ?_⟩, ?_⟩, hca⟩, hcb⟩, hda⟩, hdb⟩
        · by_contra hc; push Not at hc; exact h5_67 hc
        · by_contra hc; push Not at hc; exact h5_89 hc
      simp only [hcond, ↓reduceIte] at hchk
      simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨⟨⟨hsp, hperm⟩, hEr⟩, hNr⟩, hmapE⟩, hmapN⟩ := hchk
      refine false_of_reindex e (permH0TF2 a.1 b.1 c'.1 d'.1) hperm hmapE hmapN
        (fun _ => by rw [hcubic]; rfl) no4 no8 no16 hEr hNr
        (fun p hp h1 h2 => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with h | rfl | rfl | rfl | rfl
          · exact he_adj p h h1 h2
          · exact h4a
          · exact h4b
          · exact h5c
          · exact h5d)
        hNonTF (refuted_h0 (caseH0TF2 c'.1 d'.1) hsp)

end CaseH0

/-! ### Case `h = 1` (`n ∈ {16, 17}`) -/

section CaseH1

theorem false_of_h1 {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    (h1617 : Fintype.card V = 16 ∨ Fintype.card V = 17)
    (hh : #(highVerts G) = 1) : False := by
  have no4 : ¬HasCycleOfLength G 4 := fun h => hG.no_dyadic h.hasDyadicCycle_of_four
  have no8 : ¬HasCycleOfLength G 8 := fun h => hG.no_dyadic h.hasDyadicCycle_of_eight
  have no16 : ¬HasCycleOfLength G 16 := fun h => hG.no_dyadic ⟨4, by simpa using h⟩
  obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp hh
  have hv₀H : v₀ ∈ highVerts G := by rw [hv₀_eq]; simp
  set D := G.degree v₀ with hD_def
  have hD4 : 4 ≤ D := mem_highVerts.mp hv₀H
  have hD_bd : 1 + 2 * D ≤ Fintype.card V := one_add_two_mul_degree_le hG.min_deg no4 v₀
  have hD_odd : Odd D → 2 + 2 * D ≤ Fintype.card V := two_add_two_mul_degree_le_of_odd hG.min_deg no4
  have hlow_other : ∀ u : V, u ≠ v₀ → G.degree u = 3 := fun u hu => by
    have hge := hG.min_deg u
    by_contra hne
    have huH : u ∈ highVerts G := mem_highVerts.mpr (by omega)
    rw [hv₀_eq, Finset.mem_singleton] at huH; exact hu huH
  have hev := m17_handshaking_high_low hG.min_deg
  rw [hv₀_eq, Finset.sum_singleton, Finset.card_singleton] at hev
  obtain ⟨m, hm⟩ := hev
  obtain ⟨t, e0, htD, hb2, _, he0, hEr0, hE0⟩ :=
    m17_exists_star_outside_equiv hG.min_deg no4 v₀
      (fun u hu => hlow_other u ((G.mem_neighborFinset _ _).mp hu).ne.symm)
  rw [← hD_def] at htD hb2 hEr0 hE0
  by_cases hD5 : 5 ≤ D
  · -- D ≥ 5 (all n = 16 cases and n = 17 D ∈ {6, 8}): direct sub = 0 refutation
    have hall := checkSpecsH1_eq_true
    simp only [checkSpecsH1, List.all_eq_true] at hall
    have hn_m : Fintype.card V ∈ ([16, 17] : List ℕ) := by rcases h1617 with h | h <;> simp [h]
    have hD_m : D ∈ ([5, 6, 7, 8] : List ℕ) := by
      rcases (show D = 5 ∨ D = 6 ∨ D = 7 ∨ D = 8 by omega) with h | h | h | h <;> simp [h]
    have ht_m : t ∈ ([0, 1, 2, 3, 4] : List ℕ) := by
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl <;> simp
    have hsp := hall (Fintype.card V) hn_m D hD_m t ht_m
    have hoddB : (D % 2 == 0 || decide (2 + 2 * D ≤ Fintype.card V)) = true := by
      by_cases ho : D % 2 = 0
      · simp [ho]
      · have := hD_odd ⟨D / 2, by omega⟩; simp [this]
    have hev0 : (3 * (Fintype.card V - 1) + D) % 2 = 0 := by omega
    simp only [hD_bd, hev0, hoddB, htD, hb2, decide_true, beq_self_eq_true, Bool.and_self,
      ↓reduceIte, List.contains_iff_mem] at hsp
    have hdeg : ∀ i : Fin (Fintype.card V), G.degree (e0 i) = degOf [(0, D)] i := by
      intro i
      rw [degOf_one_eval]
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceIte]; rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, he0]
      · simp only [hi0, ↓reduceIte]
        exact hlow_other _ (by rw [← he0]; exact fun h => hi0 (congrArg Fin.val (e0.injective h)))
    have hE_eq : m17EdgesH1 D t 0 = ddEdgesH1 D t := by
      simp [m17EdgesH1, m17ExtraEdgesH1]
    have href := refuted_h1 (Fintype.card V) D t 0 hsp
    rw [hE_eq] at href
    exact false_of_dd16Init e0 hdeg no4 no8 no16 hEr0 (fun _ h => by simp at h)
      hE0 (fun _ h => by simp at h) href
  · -- D = 4, forcing n = 17 by parity, with t ∈ {0, 1, 2}
    have hD4_eq : D = 4 := by omega
    have hcard : Fintype.card V = 17 := by omega
    let e : Fin 17 ≃ V := (Fin.castOrderIso hcard.symm).toEquiv.trans e0
    have he0' : e ⟨0, by decide⟩ = v₀ := he0
    have he_adj : ∀ p ∈ ddEdgesH1 4 t, ∀ (h1 : p.1 < 17) (h2 : p.2 < 17),
        G.Adj (e ⟨p.1, h1⟩) (e ⟨p.2, h2⟩) := fun p hp h1 h2 =>
      hE0 p (hD4_eq ▸ hp) (by omega) (by omega)
    have hdeg_f : ∀ (f : ℕ → ℕ) (hperm : isPermOn 17 f = true), f 0 = 0 →
        ∀ i : Fin 17, G.degree (e ⟨f i.1, (isPermOn_spec hperm).1 i.1 i.2⟩) = degOf [(0, 4)] i := by
      intro f hperm hf0 i
      rw [degOf_one_eval]
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceIte]
        have : (⟨f i.1, (isPermOn_spec hperm).1 i.1 i.2⟩ : Fin 17) = ⟨0, by decide⟩ :=
          Fin.ext (by dsimp; rw [hi0, hf0])
        rw [this, he0', ← hD_def, hD4_eq]
      · simp only [hi0, ↓reduceIte]
        refine hlow_other _ ?_
        rw [← he0']; intro h
        have hval : f i.1 = 0 := congrArg Fin.val (e.injective h)
        exact hi0 ((isPermOn_spec hperm).2 i.1 i.2 0 (by decide) (hval.trans hf0.symm))
    have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases ht_cases with rfl | rfl | rfl
    · -- t = 0: B₂(0) = 0-1,2,3,4; 1-5,6; 2-7,8; 3-9,10; 4-11,12
      have e01 : G.Adj (e ⟨0, by decide⟩) (e ⟨1, by decide⟩) := he_adj (0, 1) (by decide) _ _
      have e02 : G.Adj (e ⟨0, by decide⟩) (e ⟨2, by decide⟩) := he_adj (0, 2) (by decide) _ _
      have e03 : G.Adj (e ⟨0, by decide⟩) (e ⟨3, by decide⟩) := he_adj (0, 3) (by decide) _ _
      have e04 : G.Adj (e ⟨0, by decide⟩) (e ⟨4, by decide⟩) := he_adj (0, 4) (by decide) _ _
      have e15 : G.Adj (e ⟨1, by decide⟩) (e ⟨5, by decide⟩) := he_adj (1, 5) (by decide) _ _
      have e27 : G.Adj (e ⟨2, by decide⟩) (e ⟨7, by decide⟩) := he_adj (2, 7) (by decide) _ _
      have e28 : G.Adj (e ⟨2, by decide⟩) (e ⟨8, by decide⟩) := he_adj (2, 8) (by decide) _ _
      have e39 : G.Adj (e ⟨3, by decide⟩) (e ⟨9, by decide⟩) := he_adj (3, 9) (by decide) _ _
      have e310 : G.Adj (e ⟨3, by decide⟩) (e ⟨10, by decide⟩) := he_adj (3, 10) (by decide) _ _
      have e411 : G.Adj (e ⟨4, by decide⟩) (e ⟨11, by decide⟩) := he_adj (4, 11) (by decide) _ _
      have e412 : G.Adj (e ⟨4, by decide⟩) (e ⟨12, by decide⟩) := he_adj (4, 12) (by decide) _ _
      have hd5 : G.degree (e ⟨5, by decide⟩) = 3 := hlow_other _ (by rw [← he0']; intro h; have hval := congrArg Fin.val (e.injective h); dsimp at hval; omega)
      obtain ⟨a, b, hab, ha1, hb1, h5a, h5b⟩ :=
        pick_two_other_idx e (u := ⟨5, by decide⟩) (p := ⟨1, by decide⟩) hd5 e15.symm
      have ha6 : 6 ≤ a.1 := by
        by_contra hlt
        have hc : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2 ∨ a.1 = 3 ∨ a.1 = 4 ∨ a.1 = 5 := by omega
        rcases hc with h | h | h | h | h | h
        · have hae : a = ⟨0, by decide⟩ := Fin.ext h; subst hae
          exact not_adj_zero_of_gt e (D := 4) (by decide) (by rw [he0', ← hD_def, hD4_eq])
            (fun i => by fin_cases i <;> assumption) (k := ⟨5, by decide⟩) (by decide) h5a.symm
        · exact ha1 (Fin.ext h)
        · have hae : a = ⟨2, by decide⟩ := Fin.ext h; subst hae
          exact no4 (hasCycleOfLength_four e01 e15 h5a e02.symm
            (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega)
            (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega))
        · have hae : a = ⟨3, by decide⟩ := Fin.ext h; subst hae
          exact no4 (hasCycleOfLength_four e01 e15 h5a e03.symm
            (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega)
            (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega))
        · have hae : a = ⟨4, by decide⟩ := Fin.ext h; subst hae
          exact no4 (hasCycleOfLength_four e01 e15 h5a e04.symm
            (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega)
            (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega))
        · exact h5a.ne (congrArg e (Fin.ext h.symm))
      have hnot78 : ¬(a.1 = 7 ∧ b.1 = 8) := by
        rintro ⟨ha', hb'⟩
        have hae : a = ⟨7, by decide⟩ := Fin.ext ha'; subst hae
        have hbe : b = ⟨8, by decide⟩ := Fin.ext hb'; subst hbe
        exact no4 (hasCycleOfLength_four e27 h5a.symm h5b e28.symm
          (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega)
          (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega))
      have hnot910 : ¬(a.1 = 9 ∧ b.1 = 10) := by
        rintro ⟨ha', hb'⟩
        have hae : a = ⟨9, by decide⟩ := Fin.ext ha'; subst hae
        have hbe : b = ⟨10, by decide⟩ := Fin.ext hb'; subst hbe
        exact no4 (hasCycleOfLength_four e39 h5a.symm h5b e310.symm
          (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega)
          (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega))
      have hnot1112 : ¬(a.1 = 11 ∧ b.1 = 12) := by
        rintro ⟨ha', hb'⟩
        have hae : a = ⟨11, by decide⟩ := Fin.ext ha'; subst hae
        have hbe : b = ⟨12, by decide⟩ := Fin.ext hb'; subst hbe
        exact no4 (hasCycleOfLength_four e411 h5a.symm h5b e412.symm
          (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega)
          (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega))
      have hall := checkH1T0_eq_true
      simp only [checkH1T0, List.all_eq_true] at hall
      have hchk := hall a.1 (List.mem_range.mpr a.2) b.1 (List.mem_range.mpr b.2)
      have hcond : (decide (6 ≤ a.1) && decide (a.1 < b.1) && !(a.1 == 7 && b.1 == 8) &&
          !(a.1 == 9 && b.1 == 10) && !(a.1 == 11 && b.1 == 12)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
          beq_eq_false_iff_ne]
        refine ⟨⟨⟨⟨ha6, hab⟩, ?_⟩, ?_⟩, ?_⟩
        · by_contra hc; push Not at hc; exact hnot78 hc
        · by_contra hc; push Not at hc; exact hnot910 hc
        · by_contra hc; push Not at hc; exact hnot1112 hc
      simp only [hcond, ↓reduceIte] at hchk
      simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨⟨hsp, hperm⟩, hf0⟩, hEr⟩, hmapE⟩ := hchk
      refine false_of_reindex (NonEsrc := []) e (permH1T0 a.1 b.1) hperm hmapE rfl
        (hdeg_f _ hperm hf0) no4 no8 no16 hEr (fun _ h => by simp at h)
        (fun p hp h1 h2 => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with h | rfl | rfl
          · exact he_adj p h h1 h2
          · exact h5a
          · exact h5b)
        (fun _ h => by simp at h)
        (refuted_h1 17 4 0 (subH1T0 a.1 b.1) hsp)
    · -- t = 1: B₂(0) = 0-1,2,3,4; 1-2; 1-5; 2-6; 3-7,8; 4-9,10
      have e01 : G.Adj (e ⟨0, by decide⟩) (e ⟨1, by decide⟩) := he_adj (0, 1) (by decide) _ _
      have e02 : G.Adj (e ⟨0, by decide⟩) (e ⟨2, by decide⟩) := he_adj (0, 2) (by decide) _ _
      have e03 : G.Adj (e ⟨0, by decide⟩) (e ⟨3, by decide⟩) := he_adj (0, 3) (by decide) _ _
      have e04 : G.Adj (e ⟨0, by decide⟩) (e ⟨4, by decide⟩) := he_adj (0, 4) (by decide) _ _
      have e12 : G.Adj (e ⟨1, by decide⟩) (e ⟨2, by decide⟩) := he_adj (1, 2) (by decide) _ _
      have e15 : G.Adj (e ⟨1, by decide⟩) (e ⟨5, by decide⟩) := he_adj (1, 5) (by decide) _ _
      have e26 : G.Adj (e ⟨2, by decide⟩) (e ⟨6, by decide⟩) := he_adj (2, 6) (by decide) _ _
      have e37 : G.Adj (e ⟨3, by decide⟩) (e ⟨7, by decide⟩) := he_adj (3, 7) (by decide) _ _
      have e38 : G.Adj (e ⟨3, by decide⟩) (e ⟨8, by decide⟩) := he_adj (3, 8) (by decide) _ _
      have e49 : G.Adj (e ⟨4, by decide⟩) (e ⟨9, by decide⟩) := he_adj (4, 9) (by decide) _ _
      have e410 : G.Adj (e ⟨4, by decide⟩) (e ⟨10, by decide⟩) := he_adj (4, 10) (by decide) _ _
      have hd5 : G.degree (e ⟨5, by decide⟩) = 3 := hlow_other _ (by rw [← he0']; intro h; have hval := congrArg Fin.val (e.injective h); dsimp at hval; omega)
      obtain ⟨a, b, hab, ha1, hb1, h5a, h5b⟩ :=
        pick_two_other_idx e (u := ⟨5, by decide⟩) (p := ⟨1, by decide⟩) hd5 e15.symm
      have ha7 : 7 ≤ a.1 := by
        by_contra hlt
        have hc : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2 ∨ a.1 = 3 ∨ a.1 = 4 ∨ a.1 = 5 ∨ a.1 = 6 := by omega
        rcases hc with h | h | h | h | h | h | h
        · have hae : a = ⟨0, by decide⟩ := Fin.ext h; subst hae
          exact not_adj_zero_of_gt e (D := 4) (by decide) (by rw [he0', ← hD_def, hD4_eq])
            (fun i => by fin_cases i <;> assumption) (k := ⟨5, by decide⟩) (by decide) h5a.symm
        · exact ha1 (Fin.ext h)
        · have hae : a = ⟨2, by decide⟩ := Fin.ext h; subst hae
          exact no4 (hasCycleOfLength_four e01 e15 h5a e02.symm
            (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega)
            (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega))
        · have hae : a = ⟨3, by decide⟩ := Fin.ext h; subst hae
          exact no4 (hasCycleOfLength_four e01 e15 h5a e03.symm
            (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega)
            (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega))
        · have hae : a = ⟨4, by decide⟩ := Fin.ext h; subst hae
          exact no4 (hasCycleOfLength_four e01 e15 h5a e04.symm
            (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega)
            (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega))
        · exact h5a.ne (congrArg e (Fin.ext h.symm))
        · have hae : a = ⟨6, by decide⟩ := Fin.ext h; subst hae
          exact no4 (hasCycleOfLength_four e12 e26 h5a.symm e15.symm
            (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega)
            (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega))
      have hnot78 : ¬(a.1 = 7 ∧ b.1 = 8) := by
        rintro ⟨ha', hb'⟩
        have hae : a = ⟨7, by decide⟩ := Fin.ext ha'; subst hae
        have hbe : b = ⟨8, by decide⟩ := Fin.ext hb'; subst hbe
        exact no4 (hasCycleOfLength_four e37 h5a.symm h5b e38.symm
          (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega)
          (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega))
      have hnot910 : ¬(a.1 = 9 ∧ b.1 = 10) := by
        rintro ⟨ha', hb'⟩
        have hae : a = ⟨9, by decide⟩ := Fin.ext ha'; subst hae
        have hbe : b = ⟨10, by decide⟩ := Fin.ext hb'; subst hbe
        exact no4 (hasCycleOfLength_four e49 h5a.symm h5b e410.symm
          (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega)
          (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega))
      have hall := checkH1T1_eq_true
      simp only [checkH1T1, List.all_eq_true] at hall
      have hchk := hall a.1 (List.mem_range.mpr a.2) b.1 (List.mem_range.mpr b.2)
      have hcond : (decide (7 ≤ a.1) && decide (a.1 < b.1) && !(a.1 == 7 && b.1 == 8) &&
          !(a.1 == 9 && b.1 == 10)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
          beq_eq_false_iff_ne]
        refine ⟨⟨⟨ha7, hab⟩, ?_⟩, ?_⟩
        · by_contra hc; push Not at hc; exact hnot78 hc
        · by_contra hc; push Not at hc; exact hnot910 hc
      simp only [hcond, ↓reduceIte] at hchk
      simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨⟨hsp, hperm⟩, hf0⟩, hEr⟩, hmapE⟩ := hchk
      refine false_of_reindex (NonEsrc := []) e (permH1T1 a.1 b.1) hperm hmapE rfl
        (hdeg_f _ hperm hf0) no4 no8 no16 hEr (fun _ h => by simp at h)
        (fun p hp h1 h2 => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with h | rfl | rfl
          · exact he_adj p h h1 h2
          · exact h5a
          · exact h5b)
        (fun _ h => by simp at h)
        (refuted_h1 17 4 1 (subH1T1 a.1 b.1) hsp)
    · -- t = 2: B₂(0) = 0-1,2,3,4; 1-2, 3-4; 1-5, 2-6, 3-7, 4-8
      have e01 : G.Adj (e ⟨0, by decide⟩) (e ⟨1, by decide⟩) := he_adj (0, 1) (by decide) _ _
      have e02 : G.Adj (e ⟨0, by decide⟩) (e ⟨2, by decide⟩) := he_adj (0, 2) (by decide) _ _
      have e03 : G.Adj (e ⟨0, by decide⟩) (e ⟨3, by decide⟩) := he_adj (0, 3) (by decide) _ _
      have e04 : G.Adj (e ⟨0, by decide⟩) (e ⟨4, by decide⟩) := he_adj (0, 4) (by decide) _ _
      have e12 : G.Adj (e ⟨1, by decide⟩) (e ⟨2, by decide⟩) := he_adj (1, 2) (by decide) _ _
      have e15 : G.Adj (e ⟨1, by decide⟩) (e ⟨5, by decide⟩) := he_adj (1, 5) (by decide) _ _
      have e26 : G.Adj (e ⟨2, by decide⟩) (e ⟨6, by decide⟩) := he_adj (2, 6) (by decide) _ _
      have hd5 : G.degree (e ⟨5, by decide⟩) = 3 := hlow_other _ (by rw [← he0']; intro h; have hval := congrArg Fin.val (e.injective h); dsimp at hval; omega)
      have hd6 : G.degree (e ⟨6, by decide⟩) = 3 := hlow_other _ (by rw [← he0']; intro h; have hval := congrArg Fin.val (e.injective h); dsimp at hval; omega)
      obtain ⟨a, b, hab, ha1, hb1, h5a, h5b⟩ :=
        pick_two_other_idx e (u := ⟨5, by decide⟩) (p := ⟨1, by decide⟩) hd5 e15.symm
      have ha7 : 7 ≤ a.1 := by
        by_contra hlt
        have hc : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2 ∨ a.1 = 3 ∨ a.1 = 4 ∨ a.1 = 5 ∨ a.1 = 6 := by omega
        rcases hc with h | h | h | h | h | h | h
        · have hae : a = ⟨0, by decide⟩ := Fin.ext h; subst hae
          exact not_adj_zero_of_gt e (D := 4) (by decide) (by rw [he0', ← hD_def, hD4_eq])
            (fun i => by fin_cases i <;> assumption) (k := ⟨5, by decide⟩) (by decide) h5a.symm
        · exact ha1 (Fin.ext h)
        · have hae : a = ⟨2, by decide⟩ := Fin.ext h; subst hae
          exact no4 (hasCycleOfLength_four e01 e15 h5a e02.symm
            (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega)
            (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega))
        · have hae : a = ⟨3, by decide⟩ := Fin.ext h; subst hae
          exact no4 (hasCycleOfLength_four e01 e15 h5a e03.symm
            (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega)
            (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega))
        · have hae : a = ⟨4, by decide⟩ := Fin.ext h; subst hae
          exact no4 (hasCycleOfLength_four e01 e15 h5a e04.symm
            (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega)
            (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega))
        · exact h5a.ne (congrArg e (Fin.ext h.symm))
        · have hae : a = ⟨6, by decide⟩ := Fin.ext h; subst hae
          exact no4 (hasCycleOfLength_four e12 e26 h5a.symm e15.symm
            (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega)
            (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega))
      by_cases h578 : a.1 = 7 ∧ b.1 = 8
      · obtain ⟨ha', hb'⟩ := h578
        have hae : a = ⟨7, by decide⟩ := Fin.ext ha'; subst hae
        have hbe : b = ⟨8, by decide⟩ := Fin.ext hb'; subst hbe
        obtain ⟨c', d', hcd, hc2, hd2, h6c, h6d⟩ :=
          pick_two_other_idx e (u := ⟨6, by decide⟩) (p := ⟨2, by decide⟩) hd6 e26.symm
        have hc7 : 7 ≤ c'.1 := by
          by_contra hlt
          have hc : c'.1 = 0 ∨ c'.1 = 1 ∨ c'.1 = 2 ∨ c'.1 = 3 ∨ c'.1 = 4 ∨ c'.1 = 5 ∨ c'.1 = 6 := by omega
          rcases hc with h | h | h | h | h | h | h
          · have hce : c' = ⟨0, by decide⟩ := Fin.ext h; subst hce
            exact not_adj_zero_of_gt e (D := 4) (by decide) (by rw [he0', ← hD_def, hD4_eq])
              (fun i => by fin_cases i <;> assumption) (k := ⟨6, by decide⟩) (by decide) h6c.symm
          · have hce : c' = ⟨1, by decide⟩ := Fin.ext h; subst hce
            exact no4 (hasCycleOfLength_four e02 e26 h6c e01.symm
              (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega)
              (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega))
          · exact hc2 (Fin.ext h)
          · have hce : c' = ⟨3, by decide⟩ := Fin.ext h; subst hce
            exact no4 (hasCycleOfLength_four e02 e26 h6c e03.symm
              (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega)
              (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega))
          · have hce : c' = ⟨4, by decide⟩ := Fin.ext h; subst hce
            exact no4 (hasCycleOfLength_four e02 e26 h6c e04.symm
              (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega)
              (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega))
          · have hce : c' = ⟨5, by decide⟩ := Fin.ext h; subst hce
            exact no4 (hasCycleOfLength_four e12 e26 h6c e15.symm
              (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega)
              (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega))
          · exact h6c.ne (congrArg e (Fin.ext h.symm))
        have hnot678 : ¬(c'.1 = 7 ∧ d'.1 = 8) := by
          rintro ⟨hc', hd'⟩
          have hce : c' = ⟨7, by decide⟩ := Fin.ext hc'; subst hce
          have hde : d' = ⟨8, by decide⟩ := Fin.ext hd'; subst hde
          exact no4 (hasCycleOfLength_four h5a h6c.symm h6d h5b.symm
            (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega)
            (fun he => by have hval := congrArg Fin.val (e.injective he); dsimp at hval; omega))
        have hall := checkH1T2b_eq_true
        simp only [checkH1T2b, List.all_eq_true] at hall
        have hchk := hall c'.1 (List.mem_range.mpr c'.2) d'.1 (List.mem_range.mpr d'.2)
        have hcond : (decide (7 ≤ c'.1) && decide (c'.1 < d'.1) && !(c'.1 == 7 && d'.1 == 8)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
            beq_eq_false_iff_ne]
          refine ⟨⟨hc7, hcd⟩, ?_⟩
          by_contra hc; push Not at hc; exact hnot678 hc
        simp only [hcond, ↓reduceIte] at hchk
        simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, decide_eq_true_eq] at hchk
        obtain ⟨⟨⟨⟨hsp, hperm⟩, hf0⟩, hEr⟩, hmapE⟩ := hchk
        refine false_of_reindex (NonEsrc := []) e (permH1T2 c'.1 d'.1) hperm hmapE rfl
          (hdeg_f _ hperm hf0) no4 no8 no16 hEr (fun _ h => by simp at h)
          (fun p hp h1 h2 => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with h | rfl | rfl | rfl | rfl
            · exact he_adj p h h1 h2
            · exact h5a
            · exact h5b
            · exact h6c
            · exact h6d)
          (fun _ h => by simp at h)
          (refuted_h1 17 4 2 (subH1T2b c'.1) hsp)
      · have hall := checkH1T2a_eq_true
        simp only [checkH1T2a, List.all_eq_true] at hall
        have hchk := hall a.1 (List.mem_range.mpr a.2) b.1 (List.mem_range.mpr b.2)
        have hcond : (decide (7 ≤ a.1) && decide (a.1 < b.1) && !(a.1 == 7 && b.1 == 8)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
            beq_eq_false_iff_ne]
          refine ⟨⟨ha7, hab⟩, ?_⟩
          by_contra hc; push Not at hc; exact h578 hc
        simp only [hcond, ↓reduceIte] at hchk
        simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, decide_eq_true_eq] at hchk
        obtain ⟨⟨⟨⟨hsp, hperm⟩, hf0⟩, hEr⟩, hmapE⟩ := hchk
        refine false_of_reindex (NonEsrc := []) e (permH1T2 a.1 b.1) hperm hmapE rfl
          (hdeg_f _ hperm hf0) no4 no8 no16 hEr (fun _ h => by simp at h)
          (fun p hp h1 h2 => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with h | rfl | rfl
            · exact he_adj p h h1 h2
            · exact h5a
            · exact h5b)
          (fun _ h => by simp at h)
          (refuted_h1 17 4 2 (subH1T2a a.1) hsp)

end CaseH1

/-! ### Case `h = 2` (`n ∈ {16, 17}`, `B₂(0)`-anchored) -/

section CaseH2

theorem false_of_h2 {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    (h1617 : Fintype.card V = 16 ∨ Fintype.card V = 17)
    (hh : #(highVerts G) = 2) : False := by
  have no4 : ¬HasCycleOfLength G 4 := fun h => hG.no_dyadic h.hasDyadicCycle_of_four
  have no8 : ¬HasCycleOfLength G 8 := fun h => hG.no_dyadic h.hasDyadicCycle_of_eight
  have no16 : ¬HasCycleOfLength G 16 := fun h => hG.no_dyadic ⟨4, by simpa using h⟩
  obtain ⟨a, b, hab, hHab⟩ := Finset.card_eq_two.mp hh
  have hex : ∃ v₀ v₁ : V, v₀ ≠ v₁ ∧ highVerts G = {v₀, v₁} ∧ G.degree v₁ ≤ G.degree v₀ := by
    by_cases hle : G.degree b ≤ G.degree a
    · exact ⟨a, b, hab, hHab, hle⟩
    · exact ⟨b, a, hab.symm, by rw [hHab, Finset.pair_comm], by omega⟩
  obtain ⟨v₀, v₁, hv01, hH01, hD10⟩ := hex
  have hv₀H : v₀ ∈ highVerts G := by rw [hH01]; simp
  have hv₁H : v₁ ∈ highVerts G := by rw [hH01]; simp
  set D0 := G.degree v₀ with hD0_def
  set D1 := G.degree v₁ with hD1_def
  have hD0_4 : 4 ≤ D0 := mem_highVerts.mp hv₀H
  have hD1_4 : 4 ≤ D1 := mem_highVerts.mp hv₁H
  have hD0_bd : 1 + 2 * D0 ≤ Fintype.card V := one_add_two_mul_degree_le hG.min_deg no4 v₀
  have hD1_bd : 1 + 2 * D1 ≤ Fintype.card V := one_add_two_mul_degree_le hG.min_deg no4 v₁
  have hD0_odd : Odd D0 → 2 + 2 * D0 ≤ Fintype.card V := two_add_two_mul_degree_le_of_odd hG.min_deg no4
  have hD1_odd : Odd D1 → 2 + 2 * D1 ≤ Fintype.card V := two_add_two_mul_degree_le_of_odd hG.min_deg no4
  have hlow_other : ∀ w : V, w ≠ v₀ → w ≠ v₁ → G.degree w = 3 := fun w hw0 hw1 => by
    have hge := hG.min_deg w
    by_contra hne
    have hwH : w ∈ highVerts G := mem_highVerts.mpr (by omega)
    rw [hH01, Finset.mem_insert, Finset.mem_singleton] at hwH
    rcases hwH with rfl | rfl <;> contradiction
  have hev := m17_handshaking_high_low hG.min_deg
  rw [hH01, Finset.sum_pair hv01, Finset.card_pair hv01] at hev
  obtain ⟨m, hm⟩ := hev
  obtain ⟨t0, e0, ht0, hb2, _, he0, hEr0, hE0⟩ :=
    m17_exists_star_outside_equiv hG.min_deg no4 v₀
      (fun u hu => mem_lowVerts.mp (hG.adj_high_mem_low hv₀H ((G.mem_neighborFinset _ _).mp hu)))
  rw [← hD0_def] at ht0 hb2 hEr0 hE0
  let uFin : Fin (Fintype.card V) := e0.symm v₁
  have hu_eq : e0 uFin = v₁ := e0.apply_symm_apply v₁
  have hu_ge : D0 + 1 ≤ uFin.1 := by
    by_contra hlt
    by_cases hu0 : uFin.1 = 0
    · exact hv01 (by rw [← he0, ← hu_eq]; congr 1; exact Fin.ext hu0.symm)
    · have hmem : (0, uFin.1) ∈ ddEdgesH1 D0 t0 := by
        simp only [ddEdgesH1, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl (Or.inl (Or.inl ⟨uFin.1 - 1, by omega, by ext <;> omega⟩))
      have hadj : G.Adj v₀ v₁ := by
        rw [← he0, ← hu_eq]
        exact hE0 (0, uFin.1) hmem (by omega) uFin.2
      exact hG.no_high_high_adj hv₀H hv₁H hadj
  set mode := modeOfH2 D0 t0 uFin.1 with hmode_def
  have hn_m : Fintype.card V ∈ ([16, 17] : List ℕ) := by rcases h1617 with h | h <;> simp [h]
  have hD0_m : D0 ∈ ([4, 5, 6, 7, 8] : List ℕ) := by
    rcases (show D0 = 4 ∨ D0 = 5 ∨ D0 = 6 ∨ D0 = 7 ∨ D0 = 8 by omega) with
      h | h | h | h | h <;> simp [h]
  have hD1_m : D1 ∈ ([4, 5, 6, 7, 8] : List ℕ) := by
    rcases (show D1 = 4 ∨ D1 = 5 ∨ D1 = 6 ∨ D1 = 7 ∨ D1 = 8 by omega) with
      h | h | h | h | h <;> simp [h]
  have ht0_m : t0 ∈ ([0, 1, 2, 3, 4] : List ℕ) := by
    rcases (show t0 = 0 ∨ t0 = 1 ∨ t0 = 2 ∨ t0 = 3 ∨ t0 = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> simp
  have hmode_ok : (mode = 0 ∧ 1 + 3 * D0 - 2 * t0 < Fintype.card V) ∨
      (mode = 1 ∧ 1 ≤ t0) ∨ (mode = 2 ∧ 2 * t0 < D0) := by
    dsimp only [mode, modeOfH2]
    split_ifs with h1 h2
    · exact Or.inl ⟨rfl, by omega⟩
    · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
    · exact Or.inr (Or.inr ⟨rfl, by omega⟩)
  have hm_m : mode ∈ ([0, 1, 2] : List ℕ) := by
    rcases hmode_ok with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  -- Extract permutation properties from checkPermH2All_eq_true
  have hP := checkPermH2All_eq_true
  simp only [checkPermH2All, List.all_eq_true] at hP
  have hP1 := hP (Fintype.card V) hn_m D0 hD0_m t0 ht0_m
  simp only [ht0, hb2, decide_true, Bool.and_self, ↓reduceIte, List.all_eq_true] at hP1
  have hP2 := hP1 uFin.1 (List.mem_range.mpr uFin.2)
  simp only [hu_ge, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hP2
  obtain ⟨⟨⟨⟨hperm, hf0⟩, hfu⟩, hne0⟩, hmapE⟩ := hP2
  -- Extract spec membership from checkSpecsH2_eq_true
  have hS := checkSpecsH2_eq_true
  simp only [checkSpecsH2, List.all_eq_true] at hS
  have hS1 := hS (Fintype.card V) hn_m D0 hD0_m D1 hD1_m t0 ht0_m mode hm_m
  have ho0 : (D0 % 2 == 0 || decide (2 + 2 * D0 ≤ Fintype.card V)) = true := by
    by_cases ho : D0 % 2 = 0
    · simp [ho]
    · simp [hD0_odd ⟨D0 / 2, by omega⟩]
  have ho1 : (D1 % 2 == 0 || decide (2 + 2 * D1 ≤ Fintype.card V)) = true := by
    by_cases ho : D1 % 2 = 0
    · simp [ho]
    · simp [hD1_odd ⟨D1 / 2, by omega⟩]
  have hev0 : (3 * (Fintype.card V - 2) + D0 + D1) % 2 = 0 := by omega
  have hmB : (((mode == 0) && decide (1 + 3 * D0 - 2 * t0 < Fintype.card V)) ||
      ((mode == 1) && decide (1 ≤ t0)) ||
      ((mode == 2) && decide (2 * t0 < D0))) = true := by
    rcases hmode_ok with ⟨h, hb⟩ | ⟨h, hb⟩ | ⟨h, hb⟩ <;> simp [h, hb]
  simp only [hD10, hD0_bd, hD1_bd, ho0, ho1, hev0, ht0, hb2, hmB, decide_true, beq_self_eq_true,
    Bool.and_self, ↓reduceIte, List.contains_iff_mem] at hS1
  -- Apply false_of_reindex
  refine false_of_reindex (NonEsrc := []) e0 (permH2 D0 t0 uFin.1) hperm hmapE rfl ?_
    no4 no8 no16 hEr0 (fun _ h => by simp at h) hE0 (fun _ h => by simp at h)
    (refuted_h2 (Fintype.card V) D0 D1 t0 mode hS1)
  intro i
  rw [degOf_pair_eval (Ne.symm hne0), ← hmode_def]
  by_cases hi0 : i.1 = 0
  · simp only [hi0, ↓reduceIte]
    have : (⟨permH2 D0 t0 uFin.1 i.1, (isPermOn_spec hperm).1 i.1 i.2⟩ : Fin (Fintype.card V)) =
        ⟨0, by omega⟩ := Fin.ext (by dsimp; rw [hi0, hf0])
    rw [this, he0]
  · simp only [hi0, ↓reduceIte]
    by_cases him : i.1 = m17High2 D0 t0 mode
    · simp only [him, ↓reduceIte]
      have : (⟨permH2 D0 t0 uFin.1 i.1, (isPermOn_spec hperm).1 i.1 i.2⟩ : Fin (Fintype.card V)) =
          uFin := Fin.ext (by dsimp; rw [him, hmode_def, hfu])
      rw [this, hu_eq]
    · simp only [him, ↓reduceIte]
      refine hlow_other _ ?_ ?_
      · rw [← he0]; intro h
        have hv : permH2 D0 t0 uFin.1 i.1 = 0 := congrArg Fin.val (e0.injective h)
        exact hi0 ((isPermOn_spec hperm).2 i.1 i.2 0 (by omega) (hv.trans hf0.symm))
      · rw [← hu_eq]; intro h
        have hv : permH2 D0 t0 uFin.1 i.1 = uFin.1 := congrArg Fin.val (e0.injective h)
        have hmlt : m17High2 D0 t0 mode < Fintype.card V := by
          rcases hmode_ok with ⟨h', hb⟩ | ⟨h', hb⟩ | ⟨h', hb⟩ <;> simp [h', m17High2] <;> omega
        have hfu' : permH2 D0 t0 uFin.1 (m17High2 D0 t0 mode) = uFin.1 := by rw [hmode_def, hfu]
        exact him ((isPermOn_spec hperm).2 i.1 i.2 (m17High2 D0 t0 mode) hmlt (hv.trans hfu'.symm))

end CaseH2

end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Markstrom17
