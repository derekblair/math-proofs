module

public import K4D9B.Usc11
public import K4D9B.Ch.B10K

/-!
K4D9B.Lab11 — Bank11 at graph level (native, Neon review pending): every 11-set `Q` with `|C[Q]| ≥ 25` is a labelled
copy of some bank11 rep (the first half of `usc11`: DeltaLe3(11) → Bank10 → attach (Step10)). Also: the only bank10 rep
with ≥ 25 edges is index 292.
-/

@[expose] public section
namespace K4D9B.St
open SimpleGraph KGen K4D10F K4D10S.CS K4D10M K4D9B K4D9B.L

variable {V : Type*} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false

open Classical in
theorem bank11_lab (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 9) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17)
    (Q : Finset V) (hQ : Q.card = 11) (h25 : 25 ≤ (inK C Q).card) :
    ∃ k < 155, ∃ e, Lab 11 (edgeInducedGraph G C hC.1) Q e (bank11.getD k 0) := by
  obtain ⟨v, hvQ, hv3⟩ := K4D9B.DL.deltaLe3_11 G hdeg hC8 C hC hsp Q hQ h25
  have hQ' : (Q.erase v).card = 10 := by rw [Finset.card_erase_of_mem hvQ, hQ]
  have hsplit := inK_le_erase C (edgeInducedGraph G C hC.1) (fun _ _ => Iff.rfl) Q v
  have hfQ : Q.filter ((edgeInducedGraph G C hC.1).Adj v) = (Q.erase v).filter ((edgeInducedGraph G C hC.1).Adj v) := by
    conv_lhs => rw [← Finset.insert_erase hvQ]
    exact filter_insert_irrefl _ _ _
  rw [hfQ] at hv3 hsplit
  obtain ⟨k, hk, hcut, e, hL⟩ := bank10_lab G hdeg hC8 C hC hsp (Q.erase v) hQ' (by omega)
  have hE := inK_le_ecnt hL
  have hlen := nb_len hL v
  have hgood := step10 k hk hcut ((List.range 10).filter (fun i => decide ((edgeInducedGraph G C hC.1).Adj v (e i))))
    (nb_mem 10 _ (by rw [hlen]; exact hv3)) (by rw [hlen]; omega)
  have hext := hL.extend (by norm_num) v (by simp)
    ((List.range 10).filter (fun i => decide ((edgeInducedGraph G C hC.1).Adj v (e i)))) nb_lt (fun i hi => by simp [hi]) (hPn10 k hk)
  rw [Finset.insert_erase hvQ] at hext
  obtain ⟨T, hT, e', hL'⟩ := att_graph (by norm_num) hgood G hdeg hC8 C hC hsp hext
  obtain ⟨k', hk', rfl⟩ := getD_of_mem hT
  exact ⟨k', by rw [bank11_length] at hk'; exact hk', e', hL'⟩

theorem b292 (k : ℕ) (hk : k < 307) (h25 : 25 ≤ ecnt 10 (bank10.getD k 0)) : bank10.getD k 0 = 156107598402629441175338422225808993000686590 := by
  have hb := K4D9B.Ch.B10K.all_mem _ (K4D9B.L.getD_mem' (c := bank10) (by rw [bank10_length]; exact hk))
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  omega

end K4D9B.St
end
