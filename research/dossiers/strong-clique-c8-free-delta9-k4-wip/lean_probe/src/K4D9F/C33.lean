module

public import K4D9F.MainC
import K4D9F.Cell50
import K4D9P.Cell43.Comp
import K4D9P.Cell43.Count
import K4D9P.Cell43.Setup
import K4D9P.QGlue
import K4D9P.QHV
import K4D9P.QT.E16.Root
import K4D9P.QT.E17.Root
import K4D9P.Q33.K16
import K4D9P.Q33.K17
import K4D9P.Q33.K6

/-!
K4D9F.C33 — the (3,3) open cell at Δ = 9 (DESIGN_NU §4, Route B; native, Neon review pending). A violation (|C| ≥ 43)
has E ≤ hD 3 = 17 avoiding edges and n_x ≥ 25 − E for x ∈ U (`nx_lb9`), so E ≥ 16 and |Wset| = 7 (`comp_shape`: the
5 + 3 shape has E = 13). The Q-list trees `K4D9P.QT.E16/E17.root` with the U-free QH cores (`K4D9P.Q33.K16/K17`, A = 5)
give n_x ≤ 5 unless C[W] is the survivor 2097120 (K₆ + pendant at E = 16), where e(G[U]) = 0, n_x ≥ 9 and
`K4D9P.Q33.k6_in_33` closes.
-/

@[expose] public section
namespace K4D9F
open SimpleGraph KGen K4D10F K4D10M K4D9C K4D9P K4D9P.Cell43

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem q33_pr_inj : ∀ p < 21, ∀ p' < 21, pr p = pr p' → p = p' := by decide

private theorem q33_k6 : ∀ a < 6, ∀ b < 6, a ≠ b → adjQ (cqOf 2097120) a b = true := by decide

theorem openCell9_33 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) : OpenCell9 G C hC 3 3 := by
  intro U hU hT hsp _
  by_contra hgt
  push Not at hgt
  let _ : DecidableRel (edgeInducedGraph G C hC.1).Adj := Classical.decRel _
  have hloop : ∀ v, s(v, v) ∉ C := fun v h => G.loopless.irrefl _ (hC.1 _ h)
  have hsc := sc_of G C hC
  have hfree := free_of G hC8
  set E := (C.filter fun e => ∀ v ∈ e, v ∉ U).card with hEdef
  have hE17 : E ≤ 17 := by
    have := avoid_hD G hC8 C hC U 3 hT (by norm_num) hsp
    have h3 : hD 3 = 17 := by decide
    omega
  have hn : ∀ x ∈ U, 25 ≤ E + (extNbrs C U x).card := fun x hx => by
    have := nx_lb9 G C hC.1 hdeg U x hx
    rw [hU] at this
    omega
  have hextC : ∀ x, extNbrs C U x ⊆ (edgeInducedGraph G C hC.1).neighborFinset x := fun x w hw => by
    simp only [extNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact (mem_neighborFinset _ _ _).2 hw.2
  have hext9 : ∀ x, (extNbrs C U x).card ≤ 9 := fun x => by
    have h1 := Finset.card_le_card (hextC x)
    have h2 : (edgeInducedGraph G C hC.1).neighborFinset x ⊆ G.neighborFinset x := fun w hw =>
      (mem_neighborFinset _ _ _).2 (hsc.1 ((mem_neighborFinset _ _ _).1 hw))
    have h3 := Finset.card_le_card h2
    rw [G.card_neighborFinset_eq_degree x] at h3
    have := hdeg x
    omega
  obtain ⟨x0, hx0⟩ : U.Nonempty := Finset.card_pos.1 (by omega)
  have hE16 : 16 ≤ E := by have := hn x0 hx0; have := hext9 x0; omega
  -- |Wset| = 7
  have hc := avoid_le_choose C U hloop
  rw [← hEdef] at hc
  have h7 : (Wset C U).card = 7 := by
    have hE13 : 13 ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card := by rw [← hEdef]; omega
    rcases comp_shape G C hC.1 U hT (by convert hE13 using 3) with hW | ⟨_, _, _, _, _, _, _, _, _, _, h13⟩
    · by_contra hne
      have := Nat.choose_le_choose 2 (show (Wset C U).card ≤ 6 by omega)
      have h62 : Nat.choose 6 2 = 15 := by decide
      omega
    · exfalso
      have : E = 13 := by rw [hEdef]; convert h13 using 3
      omega
  obtain ⟨e, einj, eW, We⟩ := label (Wset C U) 7 h7 (by decide)
  have hcnt := count_gen C U e 7 21 pr prs_lt q33_pr_inj prs_cover hloop einj
    (fun v w h hv hw => We v (wset_cover C U v w h hv hw)) (fun a ha => wset_notU C U (eW a ha))
    (qmOf (edgeInducedGraph G C hC.1) e) (fun p => mem_qmOf p)
  have hxe : ∀ x ∈ U, ∀ a < 7, x ≠ e a := fun x hx a ha h => wset_notU C U (eW a ha) (h ▸ hx)
  -- low C-degree closes
  have hlow : (∀ x, (∀ a < 7, x ≠ e a) → ((edgeInducedGraph G C hC.1).neighborFinset x).card ≤ 5) → False := by
    intro hd
    have h1 := Finset.card_le_card (hextC x0)
    have := hd x0 (hxe x0 hx0)
    have := hn x0 hx0
    omega
  -- the survivor
  have hsurv : ∀ τ : Nat → Nat, (∀ a < 7, τ a < 7) → (∀ a < 7, ∀ b < 7, τ a = τ b → a = b) →
      qmOf (edgeInducedGraph G C hC.1) (fun a => e (τ a)) = 2097120 → E = 16 → False := by
    intro τ hτ hinj hq hE
    let K := (Finset.range 6).image fun a => e (τ a)
    have hK : K.card = 6 := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb h
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      exact hinj a (by omega) b (by omega) (einj _ (hτ a (by omega)) _ (hτ b (by omega)) h)
    have hKU : ∀ v ∈ K, v ∉ U := by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
      exact wset_notU C U (eW _ (hτ a (by simp at ha; omega)))
    have hKC : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (edgeInducedGraph G C hC.1).Adj a b := by
      intro v hv w hw hvw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hw
      simp only [Finset.mem_range] at ha hb
      have hab : a ≠ b := fun h => hvw (by rw [h])
      refine (cQ_qmOf (C := edgeInducedGraph G C hC.1) (e := fun a => e (τ a)) a b (by omega) (by omega)).2 ?_
      rw [hq]
      exact q33_k6 a ha b hb hab
    -- e(G[U]) = 0
    have hin := card_filter_U_add_inducedEdges_le9 G C hC.1 U 9 (fun v _ => hdeg v)
    have hma := meet_avoid C U
    rw [hU] at hin
    have hie : (inducedEdges G U).card = 0 := by omega
    have hind : ∀ y ∈ U, ∀ z ∈ U, ¬ G.Adj y z := by
      intro y hy z hz hyz
      have hm : s(y, z) ∈ inducedEdges G U := by
        simp only [inducedEdges, Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
        refine ⟨hyz, fun v hv => ?_⟩
        rcases Sym2.mem_iff.1 hv with rfl | rfl
        · exact hy
        · exact hz
      rw [Finset.card_eq_zero] at hie
      rw [hie] at hm
      simp at hm
    refine K4D9P.Q33.k6_in_33 hsc hfree U K hU hK hKU hKC hind fun x hx => ?_
    have h1 : extNbrs C U x ⊆ ((edgeInducedGraph G C hC.1).neighborFinset x).filter fun w => w ∉ U := by
      intro w hw
      have hw' := hw
      simp only [extNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hw'
      exact Finset.mem_filter.2 ⟨hextC x hw, hw'.1⟩
    have := Finset.card_le_card h1
    have := hn x hx
    omega
  rcases (by omega : E = 16 ∨ E = 17) with hE | hE
  · have hk : K4D9P.QT.E16.cores = [44336, 52016, 44584, 58024, 52760, 58520, 46256, 73008, 53936, 86448, 46628, 58148, 54804, 58644, 87564, 73256, 79016, 84776, 85272, 138032, 90536, 58274, 49058, 58770, 57234, 116234, 106160, 58864, 115056, 58352, 143792, 312838, 126476, 115304, 87192, 173144, 64417, 64913, 123913, 56944, 48752, 103536, 125360, 320517, 107624, 180824, 435203, 138776, 152216, 86820, 79140, 91404] := by decide +kernel
    have hs : K4D9P.QT.E16.survs = [2097120] := by decide +kernel
    rcases coreQ_close (E := 16) K4D9P.QT.E16.root (by rw [hk]; exact K4D9P.Q33.K16.ok) hsc hfree einj
      (hcnt.symm.trans hE) with hd | ⟨τ, hτ, hinj, hsv⟩
    · exact hlow hd
    · rw [hs, List.mem_singleton] at hsv
      exact hsurv τ hτ hinj hsv hE
  · have hk : K4D9P.QT.E17.cores = [44336, 44584, 52760, 46256, 52016, 46628, 54804, 87564, 58024, 73256, 58520, 85272, 73008, 53936, 86448, 91404, 58148, 58644, 84776, 63394, 63378, 116234] := by decide +kernel
    have hs : K4D9P.QT.E17.survs = [] := by decide +kernel
    rcases coreQ_close (E := 17) K4D9P.QT.E17.root (by rw [hk]; exact K4D9P.Q33.K17.ok) hsc hfree einj
      (hcnt.symm.trans hE) with hd | ⟨τ, hτ, hinj, hsv⟩
    · exact hlow hd
    · rw [hs] at hsv
      exact absurd hsv List.not_mem_nil

end K4D9F
end
