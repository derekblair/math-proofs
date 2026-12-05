module

public import K4D9B.Usc11a
public import K4D9B.Step10
public import K4D9B.DL.All11
public import K4D9B.Ch.B11E

/-!
K4D9B.Usc11 — B3 item 6(d) (native, Neon review pending; split, the first half is K4D9B.Usc11a).
`usc11`: every 11-set has `|C[Q]| ≤ 26` (DeltaLe3(11) with `e ≥ 25` → Bank10 → attach (Step10) → bank11, max ecnt 26).
-/

@[expose] public section
namespace K4D9B.St
open SimpleGraph KGen K4D10F K4D10S.CS K4D10M K4D9B K4D9B.L

variable {V : Type*} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false

theorem bank11_ecnt : ∀ T ∈ bank11, ecnt 11 T ≤ 26 := fun T hT => by
  have h := K4D9B.Ch.B11E.all_mem T hT
  simpa using h

open Classical in
/-- **U_sc(11) ≤ 26** -/
theorem usc11 (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 9) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17)
    (Q : Finset V) (hQ : Q.card = 11) : (inK C Q).card ≤ 26 := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨v, hvQ, hv3⟩ := K4D9B.DL.deltaLe3_11 G hdeg hC8 C hC hsp Q hQ (by omega)
  have hQ' : (Q.erase v).card = 10 := by rw [Finset.card_erase_of_mem hvQ, hQ]
  have hsplit := inK_le_erase C (edgeInducedGraph G C hC.1) (fun _ _ => Iff.rfl) Q v
  have hfQ : Q.filter ((edgeInducedGraph G C hC.1).Adj v) = (Q.erase v).filter ((edgeInducedGraph G C hC.1).Adj v) := by
    conv_lhs => rw [← Finset.insert_erase hvQ]
    exact filter_insert_irrefl _ _ _
  rw [hfQ] at hv3 hsplit
  obtain ⟨k, hk, hcut, e, hL⟩ := bank10_lab G hdeg hC8 C hC hsp (Q.erase v) hQ' (by omega)
  have hlen := nb_len hL v
  have hE := inK_le_ecnt hL
  have hgood := step10 k hk hcut ((List.range 10).filter (fun i => decide ((edgeInducedGraph G C hC.1).Adj v (e i))))
    (nb_mem 10 _ (by rw [hlen]; exact hv3)) (by rw [hlen]; omega)
  have hext := hL.extend (by norm_num) v (by simp)
    ((List.range 10).filter (fun i => decide ((edgeInducedGraph G C hC.1).Adj v (e i)))) nb_lt (fun i hi => by simp [hi]) (hPn10 k hk)
  rw [Finset.insert_erase hvQ] at hext
  obtain ⟨T, hT, e', hL'⟩ := att_graph (by norm_num) hgood G hdeg hC8 C hC hsp hext
  have h1 : (inK C Q).card ≤ ecnt 11 T := inK_le_ecnt hL'
  have := bank11_ecnt T hT
  omega

end K4D9B.St
end
