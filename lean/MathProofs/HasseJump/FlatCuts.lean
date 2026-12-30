import MathProofs.HasseJump.FlatPalette
import MathProofs.HasseJump.ExpressionCutBounds

/-! # The same outside classes and budgets at height at most two

If two vertices have a common outside neighbour, the two contacts
must face the same way at that neighbour. This identifies the row
partitions on every cut, including cuts used only in failed trials.
-/

namespace HasseJump.Clique.Flat
open HasseTreedepth Param Finset Search.Cuts
open Search.Profiles (target)

private theorem directions {V : Type} {D : V → V → Prop} (sh : Shallow D)
    {x y z : V} (e : und D x z ↔ und D y z) :
    (D x z ↔ D y z) ∧ (D z x ↔ D z y) := by
  refine ⟨⟨fun a => ?_,fun a => ?_⟩,⟨fun a => ?_,fun a => ?_⟩⟩
  · exact (e.mp (.inl a)).resolve_right (sh x z y a)
  · exact (e.mpr (.inl a)).resolve_right (sh y z x a)
  · exact (e.mp (.inr a)).resolve_left fun b => sh y z x b a
  · exact (e.mpr (.inr a)).resolve_left fun b => sh x z y b a

private theorem image_bound {V W : Type} [DecidableEq W] (S : Finset V)
    (f g : V → W) (factor : ∀ x y, f x = f y → g x = g y) :
    (S.image g).card ≤ (S.image f).card := by
  classical
  let pick (r : W) := if e : ∃ x ∈ S, f x = r then g e.choose else r
  apply card_le_card_of_surjOn pick
  intro r hr
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
  refine ⟨f x,mem_image_of_mem f hx,?_⟩
  have e : ∃ y ∈ S, f y = f x := ⟨x,hx,rfl⟩
  dsimp only [pick]
  rw [dif_pos e]
  exact factor _ _ e.choose_spec.2

variable {p : Poset}

theorem row_iff (h : p.code.height ≤ 2) (S : Finset (Fin p.code.N)) (x y : Fin p.code.N) :
    row (target true p) S x = row (target true p) S y ↔
      row (target false p) S x = row (target false p) S y := by
  rw [same,same]
  constructor
  · intro eq z hz
    obtain ⟨a,b⟩ := eq z hz
    exact ⟨or_congr a b,or_congr b a⟩
  · intro eq z hz
    exact directions (shallow h) (x := x) (y := y) (z := z) (eq z hz).1

theorem equal_load (h : p.code.height ≤ 2) (S : Finset (Fin p.code.N)) :
    load (target true p) S = load (target false p) S := by
  unfold load
  exact le_antisymm (image_bound S _ _ fun x y => (row_iff h S x y).mpr)
    (image_bound S _ _ fun x y => (row_iff h S x y).mp)

/-- Every round agrees, including rounds with too little fuel. -/
theorem equal_table (h : p.code.height ≤ 2) (k b n : ℕ) :
    table (target true p) k b n = table (target false p) k b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step (target true p) k b (table (target true p) k b n) =
      step (target false p) k b (table (target false p) k b n)
    rw [ih]
    ext S
    simp only [step,mem_filter,equal_load h]

theorem plan_iff (h : p.code.height ≤ 2) (k b : ℕ) (S : Finset (Fin p.code.N)) :
    Plan (target true p) k b S ↔ Plan (target false p) k b S := by
  have a : S ∈ table (target true p) k b (S.card+1) ↔ Plan (target true p) k b S :=
    table_iff (Nat.lt_succ_self _)
  rw [equal_table h] at a
  exact a.symm.trans (table_iff (Nat.lt_succ_self _))

theorem equal_test (h : p.code.height ≤ 2) (k b : ℕ) :
    test (target true p) k b = test (target false p) k b :=
  Bool.eq_iff_iff.mpr (test_iff.trans ((plan_iff h k b univ).trans test_iff.symm))

theorem equal_single (h : p.code.height ≤ 2) :
    single (target true p) = single (target false p) := by
  have eq (j : ℕ) : single (target true p) ≤ j ↔ single (target false p) ≤ j := by
    rw [single_spec,single_spec,plan_iff h]
  exact Nat.le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

theorem equal_paired (h : p.code.height ≤ 2) :
    Search.Cuts.paired (target true p) = Search.Cuts.paired (target false p) := by
  have eq (j : ℕ) : Search.Cuts.paired (target true p) ≤ j ↔ Search.Cuts.paired (target false p) ≤ j := by
    rw [Search.Cuts.paired_spec,Search.Cuts.paired_spec,plan_iff h]
  exact Nat.le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

theorem equal_lower (h : p.code.height ≤ 2) : lower true p = lower false p :=
  congrArg (max 1) (equal_single h)

theorem equal_upper (h : p.code.height ≤ 2) : upper true p = upper false p :=
  equal_paired h

end HasseJump.Clique.Flat
