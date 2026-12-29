import MathProofs.HasseJump.ExpressionProbeExchange

/-! # Adding and exchanging independent representatives

Only tags outside the prescribed set move. The span used for the
fixed vertices therefore stays unchanged. An exchange leaves the
previous owner of the removed tag free for the following step.
-/

namespace HasseJump.Clique.Search.Probe
open Finset

variable {V : Type} [DecidableEq V] {G : V → V → Prop} [DecidableRel G]
  {W U : Finset V} {B : Finset (V × Bool)} {p q : V × Bool}

theorem Matching.add (h : Matching G W U B) (free : p.1 ∈ U \ W)
    (miss : Missing B p.1) (out : ¬ Spanned G B p) :
    Matching G W U (insert p B) ∧ (insert p B).card = B.card + 1 := by
  have fresh : p ∉ B := fun m => miss p m rfl
  have outside : p ∉ owners W := fun m => (mem_sdiff.mp free).2 (mem_product.mp m).1
  refine ⟨⟨?_,?_,h.ind.insert out,?_⟩,card_insert_of_notMem fresh⟩
  · intro x hx
    rcases mem_insert.mp hx with eq | old
    · rw [eq]
      exact (mem_sdiff.mp free).1
    exact h.inside x old
  · intro x hx y hy opt e
    rcases mem_insert.mp hx with a | a <;> rcases mem_insert.mp hy with b | b
    · exact a.trans b.symm
    · exact (miss y b (e.symm.trans (congrArg Prod.fst a))).elim
    · exact (miss x a (e.trans (congrArg Prod.fst b))).elim
    · exact h.unique x a y b opt e
  · rw [insert_inter_of_notMem outside]
    exact h.fixed

theorem Matching.replace (h : Matching G W U B) (free : p.1 ∈ U \ W)
    (miss : Missing B p.1) (hq : q ∈ B) (opt : q.1 ∉ W)
    (out : ¬ Spanned G (B.erase q) p) :
    Matching G W U (insert p (B.erase q)) ∧ (insert p (B.erase q)).card = B.card ∧
      Missing (insert p (B.erase q)) q.1 := by
  have outside : q ∉ B ∩ owners W := fun m => opt (mem_product.mp (mem_inter.mp m).2).1
  have sub : B.erase q ⊆ B := erase_subset _ _
  have kept : Matching G W U (B.erase q) := by
    refine ⟨fun x hx => h.inside x (sub hx),
      fun x hx y hy => h.unique x (sub hx) y (sub hy),h.ind.sub sub,?_⟩
    rw [erase_inter,erase_eq_of_notMem outside]
    exact h.fixed
  have vacant : Missing (B.erase q) p.1 := fun x hx => miss x (sub hx)
  obtain ⟨updated,count⟩ := kept.add free vacant out
  refine ⟨updated,count.trans (card_erase_add_one hq),?_⟩
  intro x hx e
  rcases mem_insert.mp hx with eq | old
  · exact miss q hq (e.symm.trans (congrArg Prod.fst eq))
  obtain ⟨ne,m⟩ := mem_erase.mp old
  exact ne (h.unique q hq x m opt e.symm).symm

theorem Matching.bound [Fintype V] (h : Matching G W U B) : B.card ≤ Fintype.card V := by
  have independent : LinearIndependent (ZMod 2) (fun x : ↥B => pairVector G x.val) := h.ind
  simpa only [Fintype.card_coe,Module.finrank_pi] using independent.fintype_card_le_finrank

end HasseJump.Clique.Search.Probe
