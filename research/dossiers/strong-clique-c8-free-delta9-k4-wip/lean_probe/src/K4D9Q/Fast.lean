module

public import K4D9Q.Step

/-!
K4D9Q.Fast — `extOKf`: `extOK` with the class degrees and edge count supplied (checked once), so that rejecting a mask
`N` costs O(n) (native, Neon review pending). `extOK_of_f` converts.
-/

@[expose] public section
namespace K4D9Q
open K4D9C K4D9P

theorem adjR_symm (g : List Nat) (a b : Nat) : adjR g a b = adjR g b a := by
  unfold adjR
  rcases Nat.lt_trichotomy a b with h | rfl | h
  · simp [h, Nat.not_lt.2 (Nat.le_of_lt h)]
  · rfl
  · simp [h, Nat.not_lt.2 (Nat.le_of_lt h)]

theorem ec_append {g : List Nat} {n : Nat} (hg : g.length = n) (N : Nat) :
    ec (adjR (g ++ [N])) (n + 1) = ec (adjR g) n + cnt (fun a => mem N a) n := by
  show ec (adjR (g ++ [N])) n + cnt (fun a => adjR (g ++ [N]) a n) n = _
  rw [ec_congr _ (adjR g) n (fun a ha b hb => adjR_append_lt hg N ha hb),
    cnt_congr _ _ n (fun a ha => (adjR_append_last hg N ha).1)]

theorem dg_append_lt {g : List Nat} {n : Nat} (hg : g.length = n) (N : Nat) {a : Nat} (ha : a < n) :
    dg (adjR (g ++ [N])) (n + 1) a = dg (adjR g) n a + (if mem N a then 1 else 0) := by
  rw [dg_succ, dg_congr _ (adjR g) n a (fun b hb => adjR_append_lt hg N ha hb), (adjR_append_last hg N ha).1]
  have : (n != a) = true := by simp; omega
  rw [this, Bool.true_and]

theorem dg_append_last {g : List Nat} {n : Nat} (hg : g.length = n) (N : Nat) :
    dg (adjR (g ++ [N])) (n + 1) n = cnt (fun a => mem N a) n := by
  rw [dg_last _ n (fun a _ b _ => adjR_symm _ a b)]
  exact cnt_congr _ _ n (fun a ha => (adjR_append_last hg N ha).1)

theorem rejF_eq {n th Emax : Nat} {g degs : List Nat} {ecg : Nat} (hg : g.length = n)
    (hd : degs = (List.range n).map (dg (adjR g) n)) (he : ecg = ec (adjR g) n) (N : Nat) :
    rejF n th Emax degs ecg N = rej n th Emax g N := by
  unfold rejF rej
  simp only
  rw [ec_append hg N, dg_append_last hg N, ← he]
  have key : ((List.range n).any fun a => decide (degs.getD a 0 + (if mem N a then 1 else 0) < cnt (fun a => mem N a) n)) =
      ((List.range n).any fun a => decide (dg (adjR (g ++ [N])) (n + 1) a < cnt (fun a => mem N a) n)) := by
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
    constructor <;> rintro ⟨a, ha, h⟩ <;> refine ⟨a, ha, ?_⟩ <;>
      rw [dg_append_lt hg N ha, hd, getD_map_range _ _ _ _ ha] at * <;> exact h
  rw [key]

theorem extOK_of_f {n th Emax : Nat} {cores : List Core} {L : List (List Nat)} {disc : Bool} {g degs : List Nat}
    {ecg : Nat} {wit : List (Nat × Wit)} (h : extOKf n th Emax cores L disc g degs ecg wit = true) :
    g.length = n ∧ extOK n th Emax cores L disc g wit = true := by
  simp only [extOKf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hg, hd⟩, he⟩, hf⟩, hw⟩ := h
  refine ⟨hg, ?_⟩
  simp only [extOK, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, hw⟩
  rw [← hf]
  congr 1
  funext N
  rw [rejF_eq hg hd he N]

theorem chunk_ok {n th Emax : Nat} {cores : List Core} {L Lp : List (List Nat)} {disc : Bool}
    {DG : List (List Nat)} {EC : List Nat} {W : List (List (Nat × Wit))} {a len : Nat}
    (h : (List.range' a len).all (fun j => extOKf n th Emax cores L disc (Lp.getD j []) (DG.getD (j - a) [])
      (EC.getD (j - a) 0) (W.getD (j - a) [])) = true) (j : Nat) (h1 : a ≤ j) (h2 : j < a + len) :
    (Lp.getD j []).length = n ∧ ∃ wit, extOK n th Emax cores L disc (Lp.getD j []) wit = true := by
  have := extOK_of_f (List.all_eq_true.1 h j (List.mem_range'_1.2 ⟨h1, h2⟩))
  exact ⟨this.1, _, this.2⟩

end K4D9Q
end
