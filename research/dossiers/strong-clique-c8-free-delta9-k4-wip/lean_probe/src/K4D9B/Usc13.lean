module

public import K4D9B.Lab11
public import K4D9B.C11.S
public import K4D9B.U12.Sound
public import K4D9B.U12.All
public import K4D9B.U12.Cov

/-!
K4D9B.Usc13 — B3 item 7, route (a') (native, Neon review pending; replaces the DeltaLe(12/13) trees, kept in
k4d9/b3d9/usc13a/Usc13_trees.lean.bak). `usc12'`: every 12-set of a strong clique of a C₈-free, Δ ≤ 9, 7-sparse graph has
`|C[Q]| ≤ 28`. If `e ≥ 29`, a vertex `v` of minimum C-degree `d` has `12 d ≤ 2 e`, and with `usc11` on `Q − v`
(`e ≤ 26 + d`) this gives `d ≤ 5` and `e(Q − v) ≥ 25`, so `Q − v` is a labelled bank11 rep (`bank11_lab`); it is not an
SC-cut rep (`cut11_false`), so it lies in `via0 ∨ via1` (K4D9B.U12.Cov) and `chkP` (K4D9B.U12.All) refutes the attachment of `v` (`att12_false`).
`usc12` (≤ 30) follows; `usc13`: a 13-set with `e ≥ 34` has a vertex with `13 d ≤ 2 e` and `e ≤ 28 + d` (`usc12'`), so
`d ≤ 5` and `e ≤ 33`.
-/

@[expose] public section
namespace K4D9B.St
open SimpleGraph KGen K4D10F K4D10S.CS K4D10M K4D9B K4D9B.L K4D9B.C11

variable {V : Type*} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false

open Classical in
/-- a vertex `v ∈ Q` with `|Q| · d_C(v) ≤ 2 |C[Q]|` and `|C[Q]| ≤ |C[Q − v]| + d_C(v)` -/
theorem low_vertex (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC1 : ∀ e ∈ C, e ∈ G.edgeSet) (Q : Finset V)
    (hQ : Q.Nonempty) : ∃ v ∈ Q, Q.card * ((Q.erase v).filter ((edgeInducedGraph G C hC1).Adj v)).card ≤
      2 * (inK C Q).card ∧ (inK C Q).card ≤ (inK C (Q.erase v)).card +
        ((Q.erase v).filter ((edgeInducedGraph G C hC1).Adj v)).card := by
  obtain ⟨v, hvQ, hlow⟩ := K4D9B.U12.exists_low (edgeInducedGraph G C hC1) Q hQ
  have hpc := K4D10F.pc_le_two G C hC1 Q
  rw [K4D9B.U12.pc_sum'] at hpc
  have hsplit := inK_le_erase C (edgeInducedGraph G C hC1) (fun _ _ => Iff.rfl) Q v
  have hfQ : Q.filter ((edgeInducedGraph G C hC1).Adj v) = (Q.erase v).filter ((edgeInducedGraph G C hC1).Adj v) := by
    conv_lhs => rw [← Finset.insert_erase hvQ]
    exact filter_insert_irrefl _ _ _
  rw [hfQ] at hlow hsplit
  exact ⟨v, hvQ, le_trans hlow hpc, hsplit⟩

open Classical in
/-- **U_sc(12) ≤ 28** -/
theorem usc12' (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 9) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17)
    (Q : Finset V) (hQ : Q.card = 12) : (inK C Q).card ≤ 28 := by
  by_contra hlt
  push_neg at hlt
  have hne : Q.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨v, hvQ, hlow, hsplit⟩ := low_vertex G C hC.1 Q hne
  rw [hQ] at hlow
  have hQ' : (Q.erase v).card = 11 := by rw [Finset.card_erase_of_mem hvQ, hQ]
  have h26 := usc11 G hdeg hC8 C hC hsp (Q.erase v) hQ'
  obtain ⟨k, hk, e, hL⟩ := bank11_lab G hdeg hC8 C hC hsp (Q.erase v) hQ' (by omega)
  by_cases hcut : k ∈ cut11
  · exact cut11_false G hC8 C hC hL hcut
  obtain ⟨H, Wp, R, hchk, hres⟩ := K4D9B.U12.all_ok' k (K4D9B.U12.cover k hk hcut)
  have hE := inK_le_ecnt hL
  have hlen := nb_len hL v
  have hext := hL.extend (by norm_num) v (by simp)
    ((List.range 11).filter (fun i => decide ((edgeInducedGraph G C hC.1).Adj v (e i)))) nb_lt (fun i hi => by simp [hi])
    (K4D9B.U12.chkP_pn hchk)
  rw [Finset.insert_erase hvQ] at hext
  exact K4D9B.U12.att12_false hchk hres G hdeg hC8 C hC List.filter_sublist (by rw [hlen]; omega)
    (by rw [hlen]; omega) hext

open Classical in
/-- **U_sc(12) ≤ 30** -/
theorem usc12 (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 9) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17)
    (Q : Finset V) (hQ : Q.card = 12) : (inK C Q).card ≤ 30 := by
  have := usc12' G hdeg hC8 C hC hsp Q hQ
  omega

open Classical in
/-- **U_sc(13) ≤ 33** -/
theorem usc13 (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 9) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17)
    (Q : Finset V) (hQ : Q.card = 13) : (inK C Q).card ≤ 33 := by
  by_contra hlt
  push_neg at hlt
  have hne : Q.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨v, hvQ, hlow, hsplit⟩ := low_vertex G C hC.1 Q hne
  rw [hQ] at hlow
  have hQ' : (Q.erase v).card = 12 := by rw [Finset.card_erase_of_mem hvQ, hQ]
  have := usc12' G hdeg hC8 C hC hsp (Q.erase v) hQ'
  omega

end K4D9B.St
end
