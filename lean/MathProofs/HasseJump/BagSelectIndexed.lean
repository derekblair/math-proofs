import MathProofs.HasseJump.BagSelectIndex

/-! # Both optima from a directory built by unranking

The same guide may be used to supply the layout blocks and to run the
partition counter. Its search failure retains the layout certificate.
-/

namespace HasseJump.Frontier.Exact.Corridor
open HasseTreedepth Param Finset Detour.Guide Detour.Select
open Transfer.Traversal (Solution)

def indexed (P : Poset) (t p : ℕ) : Option Solution :=
  (guide (graph P) t p).map fun g =>
    recover P (List.finRange P.code.N) fun k U =>
      Index.directory (Colour.count (graph P) g (g.blocks p) (5*t+1) k U)

theorem indexed_eq (P : Poset) (t : ℕ) {p : ℕ} (pos : 0 < p) :
    indexed P t p = guidedScreen P t p := by
  unfold indexed guidedScreen
  cases e : guide (graph P) t p with
  | none => rfl
  | some g =>
    have h := guide_spec (t := t) (graph_sym P) pos
    rw [e] at h
    have eq : (fun k U => Index.directory (Colour.count (graph P) g
        (g.blocks p) (5*t+1) k U)) = screen (graph P) (g.blocks p) (5*t+1) := by
      funext k U
      exact Colour.index_screen (graph_sym P) h.1.2.2.1 h.2 h.1.2.1 (guide_blocks pos e).2.1
    rw [eq]

theorem indexed_spec (P : Poset) (t : ℕ) {p : ℕ} (pos : 0 < p) :
    match indexed P t p with
    | none => ∀ M, Layout (graph P) t M univ → ¬ (∀ C ∈ M, C.card ≤ p)
    | some s => Both P s := by
  rw [indexed_eq P t pos]
  exact guidedScreen_spec P t pos

end HasseJump.Frontier.Exact.Corridor
