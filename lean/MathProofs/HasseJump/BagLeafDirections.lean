import MathProofs.HasseJump.BagLeafTransition

/-! # Direct directional computation with arbitrary positive repetitions

A nonterminal starts with a join. Further copies use the same key
function and an empty padding tip. The compact state bound suffices
for the iteration, even when the wide table needs more rounds.
-/

namespace HasseJump.Frontier.Detour.Leaf.Direction
open Finset Guide

variable {n k i : ℕ} {G : Fin n → Fin n → Bool} {U A C : Area n}
  {s t : Target n} {L : Rows n} {q : Query n}

def repeatStep (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (q : Query n)
    (C : Area n) (i : ℕ) (s t : Target n) (L : Rows n) :=
  step G U A k q C i (.fork C i s t) L (tips G U A k ∅ 0)

def budget (U A : Area n) (k : ℕ) := ((U \ A).card+1)^(k+1)

theorem repeat_sound (sym : ∀ x y, G x y = G y x) (h : Correct G U k q)
    (l : L ⊆ messages G U A k (.fork C i s t)) (j : ℕ) :
    rounds (repeatStep G U A k q C i s t) L j ⊆ messages G U A k (.fork C i s t) := by
  induction j with
  | zero => exact l
  | succ j ih =>
    refine union_subset ih ?_
    unfold repeatStep
    rw [tips_eq sym]
    refine step_sound sym h ih subset_rfl ?_
    exact (mount_start (hidden G U k)).trans (push_closed sym)

theorem repeat_complete (sym : ∀ x y, G x y = G y x) (h : Correct G U k q)
    (l : L ⊆ messages G U A k (.fork C i s t))
    (start : Sends G U (.fork C i s t)
      (mount G U A (hidden G U k) (mergeRows G U A k C i
        (targetRows G U A k s) (targetRows G U A k t))) L) :
    messages G U A k (.fork C i s t) ⊆
      rounds (repeatStep G U A k q C i s t) L (budget U A k) := by
  let J := rounds (repeatStep G U A k q C i s t) L (budget U A k)
  let X := mount G U A (hidden G U k) (mergeRows G U A k C i
    (targetRows G U A k s) (targetRows G U A k t))
  have closed : repeatStep G U A k q C i s t J ⊆ J :=
    rounds_closed ((card_le_card (repeat_sound sym h l (budget U A k+1))).trans
      (messages_card sym))
  have base : X ⊆ targetRows G U A k (.fork C i s t) := by
    rw [targetRows,fullRows]
    exact rounds_start _ _ _
  have all (j) : Sends G U (.fork C i s t)
      (rounds (pushRows G U A k (hidden G U k) C i) X j) J := by
    induction j with
    | zero => exact fun v m => rounds_start _ _ _ (start v m)
    | succ j ih =>
      intro v m
      rcases mem_union.mp m with old | new
      · exact ih v old
      apply closed
      unfold repeatStep
      rw [tips_eq sym]
      exact step_complete sym h (lift_rounds sym le_rfl base j)
        (subset_refl (targetRows G U A k (.tip ∅ 0))) ih sends_messages v new
  intro w m
  obtain ⟨v,hv,rfl⟩ := mem_image.mp m
  exact all (3^U.card) v hv

def scan (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (q : Query n) :
    Target n → Rows n
  | .tip C i => tips G U A k C i
  | .fork C i s t =>
    let base := step G U A k q C i (.fork C i s t) (scan G U A k q s) (scan G U A k q t)
    rounds (repeatStep G U A k q C i s t) base (budget U A k)

theorem scan_eq (sym : ∀ x y, G x y = G y x) (h : Correct G U k q) (s : Target n) :
    scan G U A k q s = messages G U A k s := by
  induction s with
  | tip => exact tips_eq sym
  | fork C i s t il ir =>
    rw [scan,il,ir]
    have base : step G U A k q C i (.fork C i s t) (messages G U A k s) (messages G U A k t)
        ⊆ messages G U A k (.fork C i s t) := by
      refine step_sound sym h subset_rfl subset_rfl ?_
      rw [targetRows, targetRows, targetRows,fullRows]
      exact (mount_start (hidden G U k)).trans (rounds_start _ _ _)
    exact Subset.antisymm (repeat_sound sym h base _)
      (repeat_complete sym h base (step_complete sym h subset_rfl subset_rfl
        sends_messages sends_messages))

theorem scan_card (sym : ∀ x y, G x y = G y x) (h : Correct G U k q) (s : Target n) :
    (scan G U A k q s).card ≤ budget U A k := by
  rw [scan_eq sym h]
  exact messages_card sym

def solve (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (q : Query n) (s : Target n) :=
  ((scan G U A k q s).filter fun v => extendible q A v.1 v.2 U = true).image Prod.fst

theorem solve_eq (sym : ∀ x y, G x y = G y x) (h : Correct G U k q) (s : Target n) :
    solve G U A k q s = roots G U A k s := by
  rw [solve,scan_eq sym h,roots_messages sym,messageRoots]
  simp only [extendible_iff h]

theorem solve_hidden (sym : ∀ x y, G x y = G y x) (s : Target n) :
    solve G U A k (ask (hidden G U k)) s = roots G U A k s :=
  solve_eq sym ask_correct s

end HasseJump.Frontier.Detour.Leaf.Direction
