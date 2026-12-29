import MathProofs.HasseJump.ExpressionProbeRank

/-! # Test sets for a minimum binary rank separator

The two column bases may be chosen independently. They have equal
cardinality by transposition, including when one side is empty.
The minimizer is a parameter. No time bound on it is assumed here.
-/

namespace HasseJump.Clique.Search.Probe
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] (G : V → V → Prop) [DecidableRel G]
  (sym : ∀ x y, G x y → G y x)

include sym

theorem spanning_tests (S : Finset V) {I : Type} [Fintype I] (a : I → ↥(univ \ S))
    (sp : Submodule.span (ZMod 2) (Set.range ((crossMatrix G S (univ \ S)).col ∘ a)) =
      Submodule.span (ZMod 2) (Set.range (crossMatrix G S (univ \ S)).col)) :
    Tests G S (univ.image fun i => (a i).val) := by
  refine ⟨disjoint_left.mpr ?_,?_⟩
  · intro z hz m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact (mem_sdiff.mp (a i).property).2 hz
  intro x hx y hy agree z hz
  let M := crossMatrix G S (univ \ S)
  let u : ↥S := ⟨x,hx⟩
  let v : ↥S := ⟨y,hy⟩
  let w : ↥(univ \ S) := ⟨z,mem_sdiff.mpr ⟨mem_univ _,hz⟩⟩
  have eq (i) : M u (a i) = M v (a i) :=
    (entry_iff G u v (a i)).mpr (agree _ (mem_image_of_mem _ (mem_univ i))).1
  have e : G x z ↔ G y z :=
    (entry_iff G u v w).mp (column_agreement M a sp u v eq w)
  exact ⟨e,⟨fun h => sym _ _ (e.mp (sym _ _ h)),fun h => sym _ _ (e.mpr (sym _ _ h))⟩⟩

theorem rank_tests (S : Finset V) : ∃ T, Tests G S T ∧ T.card = cutRank G S := by
  let M := crossMatrix G S (univ \ S)
  obtain ⟨I,a,ha,sp,ind⟩ := exists_linearIndependent' (ZMod 2) M.col
  letI : Fintype I := Fintype.ofInjective a ha
  have inj : Function.Injective (fun i => (a i).val) :=
    fun _ _ e => ha (Subtype.ext e)
  refine ⟨_,spanning_tests G sym S a sp,?_⟩
  change (univ.image fun i => (a i).val).card = M.rank
  rw [card_image_of_injective _ inj,card_univ,Matrix.rank_eq_finrank_span_cols,← sp,
    finrank_span_eq_card ind]

theorem rank_witnesses (S : Finset V) :
    ∃ U L, Sound G ⟨S,U,L⟩ ∧ U.card = cutRank G S ∧ L.card = cutRank G S := by
  obtain ⟨U,u,hu⟩ := rank_tests G sym S
  obtain ⟨L,l,hl⟩ := rank_tests G sym (univ \ S)
  exact ⟨U,L,⟨u,l⟩,hu,hl.trans (rank_complement G sym S)⟩

theorem rank_oracle (solve : Finset V → Finset V → Finset V)
    (ok : ∀ T W, W ⊆ T → T ∩ solve T W = W ∧
      ∀ A, T ∩ A = W → cutRank G (solve T W) ≤ cutRank G A) :
    ∃ ask : Oracle V, Separates G ask ∧ ∀ T W,
      (ask T W).side = solve T W ∧ (ask T W).price = cutRank G (solve T W) := by
  choose near far sound left right using rank_witnesses G sym
  let ask : Oracle V := fun T W =>
    ⟨solve T W,near (solve T W),far (solve T W)⟩
  have price (T W) : (ask T W).price = cutRank G (solve T W) := by
    change max (near (solve T W)).card (far (solve T W)).card = _
    rw [left,right,max_self]
  refine ⟨ask,certified G (cutRank G) (rank_le_load G) ?_,fun T W => ⟨rfl,price T W⟩⟩
  intro T W sub
  exact ⟨(ok T W sub).1,sound _,(price T W).le,(ok T W sub).2⟩

end HasseJump.Clique.Search.Probe
