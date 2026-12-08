import Haar319ReversalConcrete
import Haar319SelectedCheck

namespace Haar319Matrix
open Haar319.Reversal Haar319.GraphBridge

theorem selected_of_kept (a : List (Fin 3)) (k : kept aw bw a) :
    Haar319Row.selected (a.map Fin.val) = true := by
  have ea : Haar319Row.awN ∘ (Fin.val : Fin 3 → Nat) = aw := by
    funext c
    fin_cases c <;> decide
  have eb : Haar319Row.bwN ∘ (Fin.val : Fin 3 → Nat) = bw := by
    funext c
    fin_cases c <;> decide
  unfold kept at k
  simpa only [Haar319Row.selected, Haar319Row.charge_map, ea, eb, decide_eq_true_eq] using k

theorem selected_key_injective (shift whereAt : Nat → Nat)
    (cert : Haar319Row.selectedCheck shift whereAt (List.range Haar319Row.M) = true)
    (a b : List (Fin 3)) (al : a.length = 22) (bl : b.length = 22)
    (an : Haar319.nonbacktracking a = true) (bn : Haar319.nonbacktracking b = true)
    (ka : kept aw bw a) (kb : kept aw bw b)
    (e : Haar319Row.endpoint (a.map Fin.val) = Haar319Row.endpoint (b.map Fin.val)) :
    a = b := by
  obtain ⟨i,hi,ea⟩ := Haar319Row.word_cover a al an
  obtain ⟨j,hj,eb⟩ := Haar319Row.word_cover b bl bn
  have h := Haar319Row.check_selected_injective shift whereAt _ cert
    (List.mem_range.mpr hi) (List.mem_range.mpr hj)
    (ea ▸ selected_of_kept a ka) (eb ▸ selected_of_kept b kb)
    (by rw [ea,eb,e])
  have mapEq : a.map Fin.val = b.map Fin.val := ea.symm.trans (h ▸ eb)
  clear cert al bl an bn ka kb e i hi ea j hj eb h
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons a as ih =>
    cases b with
    | nil => simp at mapEq
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at mapEq
      rw [Fin.ext mapEq.1, ih bs mapEq.2]

theorem no_cycle_through_44_of_selected_owner (shift whereAt : Nat → Nat)
    (cert : Haar319Row.selectedCheck shift whereAt (List.range Haar319Row.M) = true)
    (n : Nat) (lo : 4 ≤ n) (hi : n ≤ 44)
    (v : Fin n → Bool × genGroup) (inj : ∀ a b, v a = v b → a = b)
    (edge : ∀ i, ∃ c, groupStep (v i) c = v (nextFin (by omega) i)) : False := by
  apply no_short_bipartite_cycle groupStep (haarStep_inv groupLaw port)
    (fun s => !s.1) (fun s _ => by rcases s with ⟨b,u⟩; cases b <;> rfl)
    Origin 22 n lo hi _ _ v inj edge
  · intro s hs
    have hside : s.1 = true := by
      cases h : s.1 <;> simp_all
    refine ⟨haarShift groupLaw s.2⁻¹,haarShift_comm groupLaw port _,?_⟩
    exact Prod.ext hside (groupLaw.inv_left _)
  · exact full_injective_of_selected (selected_key_injective shift whereAt cert)

#print axioms selected_key_injective
#print axioms no_cycle_through_44_of_selected_owner
end Haar319Matrix
