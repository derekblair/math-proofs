module

public import K4D9B.Cnt
public import K4D9B.Bank9
public import K4D9B.Step9
public import K4D9B.DL.All10
public import K4D9B.Ch.B9P
public import K4D9B.Ch.B10P
public import K4D9B.Step10.C
import K4D9B.S10.K

/-!
K4D9B.Usc11a — first half of the former K4D9B.Usc11 (split for the 1000 MiB module cap; native, Neon review pending):
`bank10_lab` (DeltaLe3(10) → Bank9 → Step9 → viable bank10 rep, excluding the 166 SC-cut reps) and its helpers.
-/

@[expose] public section
namespace K4D9B.St
open SimpleGraph KGen K4D10F K4D10S.CS K4D10M K4D9B K4D9B.L

variable {V : Type*} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false

theorem lab_of_gl {H : SimpleGraph V} {Q : Finset V} {e : ℕ → V} {T : ℕ} (h1 : ∀ i < 9, e i ∈ Q)
    (h2 : ∀ i < 9, ∀ j < 9, e i = e j → i = j) (h3 : ∀ v ∈ Q, ∃ i < 9, e i = v)
    (h4 : ∀ x y, x < 9 → y < 9 → K4D9B.E9.gl H e x y = has T x y) : Lab 9 H Q e T := by
  refine ⟨h1, h2, h3, fun x hx y hy => ?_⟩
  rw [← h4 x y hx hy, K4D9B.E9.gl_true]
  exact ⟨fun h => ⟨hx, hy, h⟩, fun h => h.2.2⟩

theorem hPn9 : ∀ k < 397, ∀ y < 10, has (bank9.getD k 0) 9 y = false ∧ has (bank9.getD k 0) y 9 = false := by
  intro k hk y hy
  have h := K4D9B.Ch.B9P.all_mem _ (K4D9B.L.getD_mem' (c := bank9) (by rw [bank9_length]; exact hk))
  have h2 := List.all_eq_true.1 h y (List.mem_range.2 hy)
  revert h2
  generalize has (bank9.getD k 0) 9 y = a
  generalize has (bank9.getD k 0) y 9 = b
  cases a <;> cases b <;> decide

theorem hPn10 : ∀ k < 307, ∀ y < 11, has (bank10.getD k 0) 10 y = false ∧ has (bank10.getD k 0) y 10 = false := by
  intro k hk y hy
  have h := K4D9B.Ch.B10P.all_mem _ (K4D9B.L.getD_mem' (c := bank10) (by rw [bank10_length]; exact hk))
  have h2 := List.all_eq_true.1 h y (List.mem_range.2 hy)
  revert h2
  generalize has (bank10.getD k 0) 10 y = a
  generalize has (bank10.getD k 0) y 10 = b
  cases a <;> cases b <;> decide

theorem getD_of_mem {l : List ℕ} {T : ℕ} (h : T ∈ l) : ∃ k < l.length, l.getD k 0 = T := by
  obtain ⟨k, hk, hkT⟩ := List.getElem_of_mem h
  exact ⟨k, hk, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hkT]⟩

theorem not_sc10 {G H : SimpleGraph V} (hsc : SC G H) (hfree : ¬ cycleGraph 8 ⊑ G) {Q : Finset V} {e : ℕ → V}
    {T M : ℕ} (hL : Lab 10 H Q e T) {Am Bm : List Nat} {tA tB : List (Nat × Nat × Nat)} {pA pB : List (List Nat)}
    (h : scOK 10 M Am Bm tA tB pA pB = true) (hM : T = M) : False := by
  subst hM
  obtain ⟨-, hinj, -, hadj⟩ := hL
  exact hfree (scOK_sound hsc hinj (fun x hx y hy hxy => (hadj x hx y hy).2 hxy) h)

theorem not_cut10 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) {Q : Finset V} {e : ℕ → V} {k : ℕ}
    (hL : Lab 10 (edgeInducedGraph G C hC.1) Q e (bank10.getD k 0)) : k ∉ cut10 := fun hm =>
  K4D9B.S10.K.cut10_ok (K4D10G.Cell43.sc_of G C hC) (K4D10G.Cell43.free_of G hC8) k hm hL

open Classical in
/-- **Bank10** (graph level) -/
theorem bank10_lab (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 9) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17)
    (Q : Finset V) (hQ : Q.card = 10) (h22 : 22 ≤ (inK C Q).card) :
    ∃ k < 307, k ∉ cut10 ∧ ∃ e, Lab 10 (edgeInducedGraph G C hC.1) Q e (bank10.getD k 0) := by
  obtain ⟨v, hvQ, hv3⟩ := K4D9B.DL.deltaLe3_10 G hC8 C hC hsp Q hQ
  have hQ' : (Q.erase v).card = 9 := by rw [Finset.card_erase_of_mem hvQ, hQ]
  have hsplit := inK_le_erase C (edgeInducedGraph G C hC.1) (fun _ _ => Iff.rfl) Q v
  have hfQ : Q.filter ((edgeInducedGraph G C hC.1).Adj v) = (Q.erase v).filter ((edgeInducedGraph G C hC.1).Adj v) := by
    conv_lhs => rw [← Finset.insert_erase hvQ]
    exact filter_insert_irrefl _ _ _
  rw [hfQ] at hv3 hsplit
  obtain ⟨k9, hk9, hsc9, e, h1, h2, h3, h4⟩ := K4D9B.B9.bank9_viable G hC8 C hC hsp (Q.erase v) hQ' (by omega)
  have hk9' : k9 < 397 := by rw [bank9_length] at hk9; exact hk9
  have hL := lab_of_gl (H := edgeInducedGraph G C hC.1) h1 h2 h3 h4
  have hlen := nb_len hL v
  have hE := inK_le_ecnt hL
  have hgood := step9 k9 hk9' (by rw [show cut9 = K4D9B.B9.sc9 from rfl]; exact hsc9)
    ((List.range 9).filter (fun i => decide ((edgeInducedGraph G C hC.1).Adj v (e i))))
    (nb_mem 9 _ (by rw [hlen]; exact hv3)) (by rw [hlen]; omega)
  have hext := hL.extend (by norm_num) v (by simp)
    ((List.range 9).filter (fun i => decide ((edgeInducedGraph G C hC.1).Adj v (e i)))) nb_lt (fun i hi => by simp [hi])
    (hPn9 k9 hk9')
  rw [Finset.insert_erase hvQ] at hext
  obtain ⟨T, hT, e', hL'⟩ := att_graph (by norm_num) hgood G hdeg hC8 C hC hsp hext
  obtain ⟨k, hk, rfl⟩ := getD_of_mem hT
  exact ⟨k, by rw [bank10_length] at hk; exact hk, not_cut10 G hC8 C hC hL', e', hL'⟩

end K4D9B.St
end
