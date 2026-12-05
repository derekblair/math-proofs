module

public import K4D9F.C25
public import K4D9B.Lab11
public import K4D9B.C11.All
import K4D9B.T10

/-!
K4D9F.C25fin — cell (2,5) at Δ = 9, the single-component case `[5]` (DESIGN_REST_NEON §9(c), §10(b); native, Neon
review pending). With one component `Q` of `H − U` with `⌊|Q|/2⌋ = 5` (all others isolated vertices), every C-edge
avoiding `U` lies in `Q` and `|C[Q]| ≥ 25`. `|Q| = 10`: Bank10 rep 292, a Deg9SatEdge leaf (`T10.d292`, `|C| ≤ 39`).
`|Q| = 11`: a bank11 rep, closed by K4D9B.C11.close11.
-/

@[expose] public section
namespace K4D9F.C25
open scoped Classical
open SimpleGraph KGen K4D10M K4D10F K4D9M.LadSC K4D9F.C16 K4D10S.CS K4D9B K4D9B.L K4D9B.St

variable {V : Type*} [Fintype V]

open Classical in
theorem deg10_of (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 9) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) (U : Finset V) (hU : U.card = 2) (Q : Finset V)
    (hQU : ∀ v ∈ Q, v ∉ U) (hQin : ∀ z ∈ C, (∀ v ∈ z, v ∉ U) → ∀ v ∈ z, v ∈ Q) {e : ℕ → V} {T A : ℕ}
    (hL : Lab 10 (edgeInducedGraph G C hC.1) Q e T) {h0 h1 : ℕ} {S9 : List ℕ}
    {w7 : List (List ℕ)} {a E : ℕ} (hd : deg9OK 10 A h0 h1 S9 w7 a E = true)
    (hM : ∀ q < 10, q ∉ S9 → (2 ^ 10 - 1 - maskOf S9).testBit q = true) (hTA : T = A) (ha : a ≤ 7)
    (hT : ecnt 10 T ≤ 25) : C.card ≤ 39 := by
  subst hTA
  have h1 := K4D9B.EQ.deg9_bound G hdeg hC8 C hC U hU Q hQU hQin (by norm_num) hL hd hM
  have h2 := K4D9B.St.inK_le_ecnt hL
  omega

theorem cell5 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) (U : Finset V) (hU : U.card = 2)
    (hT : compHalfSum (edgeInducedGraph G C hC.1) U = 5) (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17)
    (c : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent) (hc : c.supp.ncard / 2 = 5) :
    C.card ≤ 42 := by
  by_contra hlt
  push Not at hlt
  have h1 := card_edgeFinset_add_inducedEdges_le_delGraph G C hC.1 U 9 (fun x _ => hdeg x)
  rw [hU] at h1
  have hTs : ∑ c : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent, c.supp.ncard / 2 =
      compHalfSum (edgeInducedGraph G C hC.1) U := rfl
  rw [hT] at hTs
  have h0 : ∀ c' : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent, c' ≠ c → c'.supp.ncard / 2 = 0 := by
    intro c' hne
    have hs := Finset.add_sum_erase Finset.univ
      (fun c : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent => c.supp.ncard / 2) (Finset.mem_univ c)
    have hle := Finset.single_le_sum
      (f := fun c : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent => c.supp.ncard / 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_erase.2 ⟨hne, Finset.mem_univ c'⟩)
    omega
  have hE : (delGraph (edgeInducedGraph G C hC.1) U).edgeFinset.card =
      ((delGraph (edgeInducedGraph G C hC.1) U).induce c.supp).edgeFinset.card := by
    rw [card_edgeFinset_delGraph_eq_sum_components, ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
    have hz : ∑ x ∈ Finset.univ.erase c, ((delGraph (edgeInducedGraph G C hC.1) U).induce x.supp).edgeFinset.card = 0 :=
      Finset.sum_eq_zero fun x hx => by
        have h00 := h0 x (Finset.ne_of_mem_erase hx)
        have hch := comp_choose G C hC U x
        rw [Nat.choose_eq_zero_of_lt (by omega : x.supp.ncard < 2)] at hch
        omega
    omega
  have hin := comp_le_inK G C hC U c
  have hS := cset_card G C hC U c
  have hQU : ∀ v ∈ cset G C hC U c, v ∉ U := by
    intro v hv
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hv
    exact (K4D10G.Cell43.del_mem G C hC.1 U).1 x.1.2
  have hQin : ∀ z ∈ C, (∀ v ∈ z, v ∉ U) → ∀ v ∈ z, v ∈ cset G C hC U c := by
    intro z hz hzU
    revert hz hzU
    refine Sym2.ind (fun a b => ?_) z
    intro hz hzU
    have ha : a ∈ ((⊤ : (edgeInducedGraph G C hC.1).Subgraph).deleteVerts (U : Set V)).verts :=
      (K4D10G.Cell43.del_mem G C hC.1 U).2 (hzU a (Sym2.mem_mk_left _ _))
    have hb : b ∈ ((⊤ : (edgeInducedGraph G C hC.1).Subgraph).deleteVerts (U : Set V)).verts :=
      (K4D10G.Cell43.del_mem G C hC.1 U).2 (hzU b (Sym2.mem_mk_right _ _))
    have hadj : (delGraph (edgeInducedGraph G C hC.1) U).Adj ⟨a, ha⟩ ⟨b, hb⟩ :=
      (K4D10G.Cell43.del_adj G C hC.1 U).2 hz
    have hne : (⟨a, ha⟩ : ((⊤ : (edgeInducedGraph G C hC.1).Subgraph).deleteVerts (U : Set V)).verts) ≠ ⟨b, hb⟩ :=
      (delGraph (edgeInducedGraph G C hC.1) U).ne_of_adj hadj
    set c' := (delGraph (edgeInducedGraph G C hC.1) U).connectedComponentMk ⟨a, ha⟩ with hc'
    have hma : (⟨a, ha⟩ : ((⊤ : (edgeInducedGraph G C hC.1).Subgraph).deleteVerts (U : Set V)).verts) ∈ c'.supp :=
      (ConnectedComponent.mem_supp_iff _ _).2 rfl
    have hmb : (⟨b, hb⟩ : ((⊤ : (edgeInducedGraph G C hC.1).Subgraph).deleteVerts (U : Set V)).verts) ∈ c'.supp :=
      (ConnectedComponent.mem_supp_iff _ _).2 (ConnectedComponent.eq.2 hadj.reachable).symm
    have h2 : 2 ≤ c'.supp.ncard := by
      have hsub : ({⟨a, ha⟩, ⟨b, hb⟩} : Set ((⊤ : (edgeInducedGraph G C hC.1).Subgraph).deleteVerts (U : Set V)).verts)
          ⊆ c'.supp := by
        intro y hy
        rcases hy with rfl | rfl
        · exact hma
        · exact hmb
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_pair hne] at this
      exact this
    have hcc : c' = c := by
      by_contra hne'
      have := h0 c' hne'
      omega
    rw [hcc] at hma hmb
    intro v hv
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact Finset.mem_image.2 ⟨⟨_, hma⟩, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.2 ⟨⟨_, hmb⟩, Finset.mem_univ _, rfl⟩
  rcases (by omega : c.supp.ncard = 10 ∨ c.supp.ncard = 11) with h | h
  · obtain ⟨k, hk, -, e, hL⟩ := bank10_lab G hdeg hC8 C hC hsp _ (hS.trans h) (by omega)
    have hec := inK_le_ecnt hL
    have hTA := b292 k hk (by omega)
    have := deg10_of G hdeg hC8 C hC U hU _ hQU hQin hL K4D9B.T10.d292 (by decide) hTA (by norm_num)
      (by rw [hTA]; decide +kernel)
    omega
  · obtain ⟨k, hk, e, hL⟩ := bank11_lab G hdeg hC8 C hC hsp _ (hS.trans h) (by omega)
    have := K4D9B.C11.close11 G hdeg hC8 C hC U hU _ hQU hQin hk hL
    omega

end K4D9F.C25

namespace K4D9F
open SimpleGraph KGen K4D10F

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **cell (2,5) at Δ = 9** -/
theorem openCell9_25 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) : OpenCell9 G C hC 2 5 :=
  openCell9_25_of G hC8 C hC hdeg (fun U hU hT hsp c hc => K4D9F.C25.cell5 G hC8 C hC hdeg U hU hT (fun K hK => by convert hsp K hK) c hc)

end K4D9F
end
