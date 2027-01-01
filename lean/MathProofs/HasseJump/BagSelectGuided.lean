import MathProofs.HasseJump.BagSelectCertified
import MathProofs.HasseJump.BagSelectToBlocks
import MathProofs.HasseJump.BagGuideBuild

/-! # From guide search to both optima

The only inputs are the numbered order and two budgets. On success
the selective search uses the computed blocks and increasing name order.
A failed guide rules out the layout promise. The alternative total
solver falls back to the unrestricted proposal source on failure.
-/

namespace HasseJump.Frontier.Exact.Corridor
open HasseTreedepth Param Finset Detour.Guide Detour.Select
open Transfer.Traversal (Solution)

variable {P : Poset} {t p : ℕ} {g : GuideTree P.code.N}

theorem guide_blocks (pos : 0 < p) (found : guide (graph P) t p = some g) :
    Layout (graph P) (5*t+1) (g.blocks p) univ ∧ Detour.Select.Apart (g.blocks p) ∧
    (∀ C ∈ g.blocks p, C.card ≤ p) ∧ (g.blocks p).card ≤ max P.code.N 1 := by
  have h := guide_spec (t := t) (graph_sym P) pos
  rw [found] at h
  exact h.1.blocks h.2 pos

theorem guide_decides (pos : 0 < p) (found : guide (graph P) t p = some g) (k : ℕ) :
    let vs := List.finRange P.code.N
    let rows := panel P vs k (offers (g.blocks p) (5*t+1) k)
    let q := listBound P.code.N (max P.code.N 1) p (5*t+1) k
    (accepts P rows k = true ↔ treewidth (HasseAdj P.code.rel) ≤ k) ∧
      rows.length ≤ (1 + P.code.N * (q + q*q)) * 2^(k+1) + 1 := by
  obtain ⟨layout,_,size,num⟩ := guide_blocks pos found
  refine ⟨layout_decides layout (List.nodup_finRange _) (by ext; simp),?_⟩
  have len := layout_length (P := P) (b := 5*t+1) (vs := List.finRange P.code.N) (k := k) size
  rw [List.length_finRange] at len
  apply len.trans
  dsimp [listBound]
  gcongr

def guided (P : Poset) (t p : ℕ) : Option Solution :=
  (guide (graph P) t p).map fun h =>
    recover P (List.finRange P.code.N) (offers (h.blocks p) (5*t+1))

theorem guided_spec (P : Poset) (t : ℕ) (pos : 0 < p) :
    match guided P t p with
    | none => ∀ L, Layout (graph P) t L univ → ¬ (∀ C ∈ L, C.card ≤ p)
    | some s => Both P s := by
  unfold guided
  cases e : guide (graph P) t p with
  | none =>
    have h := guide_spec (t := t) (graph_sym P) pos
    rw [e] at h
    exact h
  | some h =>
    exact layout_both (guide_blocks pos e).1 (List.nodup_finRange _) (by ext; simp)

theorem guided_complete (pos : 0 < p) {L : Finset (Detour.Area P.code.N)}
    (layout : Layout (graph P) t L univ) (size : ∀ C ∈ L, C.card ≤ p) :
    ∃ s, guided P t p = some s ∧ Both P s := by
  have h := guided_spec P t pos
  cases e : guided P t p with
  | none => rw [e] at h; exact (h L layout size).elim
  | some s => rw [e] at h; exact ⟨s,rfl,h⟩

def guidedTotal (P : Poset) (t p : ℕ) : Solution :=
  match guided P t (p+1) with
  | some s => s
  | none => fromNets P (List.finRange P.code.N) P.code.N 0

theorem guidedTotal_both (P : Poset) (t p : ℕ) : Both P (guidedTotal P t p) := by
  unfold guidedTotal
  cases e : guided P t (p+1) with
  | some s =>
    have h := guided_spec P t (Nat.succ_pos p)
    rw [e] at h
    exact h
  | none =>
    obtain ⟨pass,len⟩ := fallback_joint P
    obtain ⟨yes,best⟩ := (Incidence.Coded.Review.dominates_iff P _
      Incidence.Coded.Review.exhaustive_ok).mp pass
    exact ⟨yes,best,len⟩

end HasseJump.Frontier.Exact.Corridor
