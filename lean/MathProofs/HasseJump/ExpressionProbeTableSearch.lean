import MathProofs.HasseJump.ExpressionProbeTickets

/-! # Stopping at the first successful layer -/

namespace HasseJump.Clique.Search.Probe.Table
open HasseTreedepth Param Finset
open Profiles (target)

variable {p : Poset} {f : Check} {W U : Finset (Fin p.code.N)}
  {b : Bank} {B : Finset (Fin p.code.N × Bool)} {s : Tickets} {j : ℕ}

variable {T : Finset (Fin p.code.N)}

theorem exit_free (ok : Checks f) (h : Lists b B) (tab : LayerTable p W U B j s) :
    (exits f p b s).length = 0 ↔ Blocked (target false p) (layer (target false p) W U B j) B := by
  constructor
  · intro e t ht
    obtain ⟨c,m⟩ := tab.has t ht
    by_contra lost
    refine has_item (a := (name t,c)) (xs := exits f p b s) ?_ e
    refine List.mem_filter.mpr ⟨m,?_⟩
    rw [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr (mt (ok p h t).mp lost)
  · intro stop
    by_contra ne
    obtain ⟨m,test⟩ := List.mem_filter.mp (first_mem ne ((0,false),[]))
    obtain ⟨t,ht,key,_⟩ := tab.origin _ m
    have accepted := (ok p h t).mpr (stop t ht)
    rw [key] at accepted
    rw [Bool.not_eq_true'] at test
    exact Bool.eq_false_iff.mp test accepted

theorem search_layer (sub : W ⊆ T) (ok : Checks f) (h : Lists b B)
    (valid : Matching (target false p) W (allowed T W) B) (k : ℕ) :
    let s := (tick f (input p T W) b)^[k] (start (input p T W) b)
    ∃ j, LayerTable p W (allowed T W) B j s ∧ ((exits f p b s).length = 0 → j = k) := by
  induction k with
  | zero => exact ⟨0,start_spec sub h valid,fun _ => rfl⟩
  | succ k ih =>
    let prev := (tick f (input p T W) b)^[k] (start (input p T W) b)
    obtain ⟨j,tab,atEnd⟩ := ih
    rw [Function.iterate_succ_apply']
    by_cases empty : (exits f p b prev).length = 0
    · have advance : tick f (input p T W) b prev = grow f (input p T W) b prev := by
        unfold tick
        rw [show (input p T W).1 = p from rfl,decide_eq_true empty,Bool.cond_true]
      rw [advance]
      exact ⟨j+1,grow_spec sub ok h valid tab ((exit_free ok h tab).mp empty),
        fun _ => congrArg Nat.succ (atEnd empty)⟩
    · have freeze : tick f (input p T W) b prev = prev := by
        unfold tick
        rw [show (input p T W).1 = p from rfl,decide_eq_false empty,Bool.cond_false]
      rw [freeze]
      exact ⟨j,tab,fun e => (empty e).elim⟩

/-- An increasing layer can cease growing only permanently. -/
private theorem strict_growth (G : Fin p.code.N → Fin p.code.N → Prop) [DecidableRel G]
    (ne : layer G W U B (j+1) ≠ layer G W U B j) :
    j+1 ≤ (layer G W U B (j+1)).card := by
  induction j with
  | zero =>
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨layer_mono,Ne.symm ne⟩)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) lt)
  | succ k ih =>
    have before : layer G W U B (k+1) ≠ layer G W U B k := by
      intro e
      apply ne
      ext x
      rw [step_iff,e,← step_iff,e]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih before)
      (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨layer_mono,Ne.symm ne⟩)))

theorem stable (p : Poset) (W U : Finset (Fin p.code.N)) (B : Finset (Fin p.code.N × Bool)) :
    layer (target false p) W U B (p.code.N+1) = layer (target false p) W U B p.code.N := by
  by_contra ne
  have impossible := (strict_growth (p := p) (target false p) ne).trans
    ((card_le_univ _).trans_eq (Fintype.card_fin _))
  exact Nat.not_succ_le_self _ impossible

end HasseJump.Clique.Search.Probe.Table
