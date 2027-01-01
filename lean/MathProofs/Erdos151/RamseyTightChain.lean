import MathProofs.Erdos151.RamseyTightOrders
import MathProofs.Erdos151.RamseyTightDescent

/-! Classification of the two tight inner graphs. Each step uses a
forced cut and covers all its extensions up to renumbering. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts.RowMasks.CutSearch

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}

omit [Fintype V] in
theorem layout2 (h : Thin G S 1) (n : S.card = 2) (m : mass G S = 2) :
    ∃ f, Layout G S tight2 f := by
  obtain ⟨v,i⟩ := card_pos.mp (show 0 < S.card by omega)
  have empty : dual G S v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x j
    have one : Independent G {x} := fun _ _ a b e =>
      e.ne ((mem_singleton.mp a).trans (mem_singleton.mp b).symm)
    have := (h.away i).cap _ (singleton_subset_iff.mpr j) one
    simp at this
  have r : Layout G (dual G S v) [] (fun _ => v) := by
    constructor <;> simp [empty]
  have d := dual_size (G := G) i
  rw [empty,card_empty] at d
  exact extend (target := tight2) (d := 1) (t := 0) h i r n (by omega)
    (by rw [m,empty]; simp [mass]) step2

theorem layout5 (h : Thin G S 2) (n : S.card = 5) (m : mass G S = 10) :
    ∃ f, Layout G S tight5 f := by
  obtain ⟨v,i,d,q,c⟩ := h.chain_cut n (e := 5) m (q := 2) (c := 1) (by simp [ChainStep])
  obtain ⟨f,r⟩ := layout2 (h.away i) q c
  exact extend (target := tight5) h i r n d (t := 2) (by omega) step5

theorem layout8 (h : Thin G S 3) (n : S.card = 8) (m : mass G S = 20) :
    ∃ f, Layout G S tight8 f := by
  obtain ⟨v,i,d,q,c⟩ := h.chain_cut n (e := 10) m (q := 5) (c := 5) (by simp [ChainStep])
  obtain ⟨f,r⟩ := layout5 (h.away i) q c
  exact extend (target := tight8) h i r n d (t := 3) (by omega) step8

theorem layout11 (h : Thin G S 4) (n : S.card = 11) (m : mass G S = 30) :
    ∃ f, Layout G S tight11 f := by
  obtain ⟨v,i,d,q,c⟩ := h.chain_cut n (e := 15) m (q := 8) (c := 10) (by simp [ChainStep])
  obtain ⟨f,r⟩ := layout8 (h.away i) q c
  exact extend (target := tight11) h i r n d (t := 3) (by omega) step11

theorem layout14 (h : Thin G S 5) (n : S.card = 14) (m : mass G S = 40) :
    ∃ f, Layout G S tight14 f := by
  obtain ⟨v,i,d,q,c⟩ := h.chain_cut n (e := 20) m (q := 11) (c := 15) (by simp [ChainStep])
  obtain ⟨f,r⟩ := layout11 (h.away i) q c
  exact extend (target := tight14) h i r n d (t := 3) (by omega) step14

theorem layout15 (h : Thin G S 5) (n : S.card = 15) (m : mass G S = 50) :
    ∃ f, Layout G S tight15 f := by
  obtain ⟨v,i,d,q,c⟩ := h.cut15_at25 n m
  obtain ⟨f,r⟩ := layout11 (h.away i) q c
  exact extend (target := tight15) h i r n d (t := 7) (by omega) step15

end Erdos151.ActiveCuts.RowMasks.CutSearch
