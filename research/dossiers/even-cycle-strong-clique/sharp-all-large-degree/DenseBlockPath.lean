import HamiltonConnected

namespace StrongCliqueWeighted
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

/-- A transition is allowed only when every cross edge is available. -/
def BlockAdj (A : V → V → Prop) (U W : Finset V) : Prop :=
  U ≠ W ∧ ∀ a ∈ U, ∀ b ∈ W, A a b

theorem block_adj_symm (A : V → V → Prop) (hs : ∀ a b, A a b → A b a) :
    ∀ U W, BlockAdj A U W → BlockAdj A W U := by
  intro U W h
  exact ⟨h.1.symm,fun b hb a ha ↦ hs a b (h.2 a ha b hb)⟩

/-- Every forbidden other block contains a missing neighbor of some
member of U. Disjoint blocks make witness selection injective for
each fixed member; this gives a loss of at most twice the vertex cap. -/
theorem block_neighbor_lower (A : V → V → Prop) [inst : DecidableRel A]
    (S : Finset V) (P : Finset (Finset V)) (U : Finset V) (hU : U ∈ P)
    (hs : ∀ W ∈ P, W ⊆ S)
    (hd : ∀ W ∈ P, ∀ W' ∈ P, W ≠ W' → Disjoint W W')
    (D : ℕ) (hcap : ∀ a ∈ S, (S.filter (fun b ↦ b ≠ a ∧ ¬ A a b)).card ≤ D)
    (hsize : U.card ≤ 2) :
    letI : DecidableRel (BlockAdj A) := Classical.decRel _
    P.card ≤ (P.filter (BlockAdj A U)).card + 2*D+1 := by
  classical
  let E := P.filter fun W ↦ BlockAdj A U W
  let F := P.filter fun W ↦ W ≠ U ∧ ¬BlockAdj A U W
  let crowd := fun a : V ↦ P.filter
    (fun W ↦ ∃ b ∈ W, b ≠ a ∧ ¬A a b)
  have hCrowd (a : V) (ha : a ∈ U) : (crowd a).card ≤ D := by
    have hW : ∀ (W : {W // W ∈ crowd a}), ∃ b ∈ W.val, b ≠ a ∧ ¬A a b :=
      fun W ↦ (Finset.mem_filter.mp W.property).2
    choose p hp using hW
    have hi : Function.Injective p := by
      intro W W' he
      apply Subtype.ext
      by_contra hne
      have hw := (Finset.mem_filter.mp W.property).1
      have hw' := (Finset.mem_filter.mp W'.property).1
      exact Finset.disjoint_left.mp (hd _ hw _ hw' hne) (hp W).1 (he.symm ▸ (hp W').1)
    have hSub : ((crowd a).attach.image p) ⊆ S.filter (fun b ↦ b ≠ a ∧ ¬A a b) := by
      intro b hb
      obtain ⟨W,_,rfl⟩ := Finset.mem_image.mp hb
      have hw := (Finset.mem_filter.mp W.property).1
      exact Finset.mem_filter.mpr ⟨hs _ hw (hp W).1,(hp W).2⟩
    have h := (Finset.card_le_card hSub).trans (hcap a (hs _ hU ha))
    rw [Finset.card_image_of_injective _ hi,Finset.card_attach] at h
    exact h
  have hF : F ⊆ U.biUnion crowd := by
    intro W hw
    obtain ⟨hwP,hwU,hwE⟩ := Finset.mem_filter.mp hw
    have he : ¬ ∀ a ∈ U, ∀ b ∈ W, A a b := fun he ↦ hwE ⟨hwU.symm,he⟩
    push Not at he
    obtain ⟨a,ha,b,hb,hab⟩ := he
    apply Finset.mem_biUnion.mpr
    refine ⟨a,ha,Finset.mem_filter.mpr ⟨hwP,b,hb,?_,hab⟩⟩
    exact fun hab' ↦ Finset.disjoint_left.mp (hd U hU W hwP hwU.symm) ha (hab' ▸ hb)
  have hFC := (Finset.card_le_card hF).trans Finset.card_biUnion_le
  have hSum : (∑ a ∈ U, (crowd a).card) ≤ U.card*D := by
    calc
      _ ≤ ∑ _ ∈ U, D := Finset.sum_le_sum (fun a ha ↦ hCrowd a ha)
      _ = _ := by simp
  have hUF : P ⊆ E ∪ (insert U F) := by
    intro W hw
    by_cases he : BlockAdj A U W
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw,he⟩)
    apply Finset.mem_union_right
    by_cases hu : W = U
    · exact Finset.mem_insert.mpr (Or.inl hu)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hw,hu,he⟩))
  have hva := (Finset.card_le_card hUF).trans (Finset.card_union_le E (insert U F))
  have hU' : U ∉ F := by
    intro hu
    exact (Finset.mem_filter.mp hu).2.1 rfl
  rw [Finset.card_insert_of_notMem hU'] at hva
  have hM := Nat.mul_le_mul_right D hsize
  change P.card ≤ E.card+2*D+1
  omega

/-- A sufficiently dense graph of singleton-or-double blocks has
a spanning order between any two distinct prescribed blocks. -/
theorem dense_block_spanning_order (A : V → V → Prop) [DecidableRel A]
    (hA : ∀ a b, A a b → A b a)
    (S : Finset V) (P : Finset (Finset V))
    (hs : ∀ W ∈ P, W ⊆ S)
    (hd : ∀ W ∈ P, ∀ W' ∈ P, W ≠ W' → Disjoint W W')
    (D : ℕ) (hcap : ∀ a ∈ S, (S.filter (fun b ↦ b ≠ a ∧ ¬ A a b)).card ≤ D)
    (hsize : ∀ U ∈ P, U.card ≤ 2)
    (hPC : 4*D+3 ≤ P.card)
    (U W : Finset V) (hU : U ∈ P) (hW : W ∈ P) (hUW : U ≠ W) :
    ∃ l : List (Finset V), PathDensity.InSetPath (BlockAdj A) P l ∧ l.length = P.card ∧
      l.head? = some U ∧ l.getLast? = some W := by
  classical
  letI : DecidableRel (BlockAdj A) := Classical.decRel _
  refine PathDensity.spanning_path_prescribed_of_degree (BlockAdj A) (block_adj_symm A hA)
    (fun a h ↦ h.1 rfl) P U W hU hW hUW ?_
  intro a ha b hb _ _
  have h₁ := block_neighbor_lower A S P a ha hs hd D hcap (hsize a ha)
  have h₂ := block_neighbor_lower A S P b hb hs hd D hcap (hsize b hb)
  omega

#print axioms block_neighbor_lower
#print axioms dense_block_spanning_order
end StrongCliqueWeighted
