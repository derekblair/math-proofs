import MathProofs.TomarPencil.Rotation
import MathProofs.TomarPencil.Pick

/-! The ordered target counts in three cyclically related off-diagonal
squares must agree. This check involves only the skeleton. -/
namespace TomarPencil
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}

theorem TD.pairs_count (B : Finset L) :
    (TD.pairsOf B).card + B.card = B.card * B.card := by
  have d : (B ×ˢ B).filter (fun e => ¬ e.1 ≠ e.2) = B.image (fun l => (l,l)) := by
    ext ⟨l,m⟩
    simp only [mem_filter,mem_product,not_not,mem_image,Prod.mk.injEq]
    grind
  have c := card_filter_add_card_filter_not (s := B ×ˢ B) (fun e => e.1 ≠ e.2)
  rw [d,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),card_product] at c
  exact c

namespace TD.Skeleton.Selection
variable {S : T.Skeleton} {U V : Finset P} {D : Finset (Finset P)} {o : P}
  (Q : S.Selection U D o) {l m t : L} {R : Finset L}

include Q in
theorem side_sum (hr : R ∈ S.candidates) (g : t ∈ S.bundle U o)
    (k : t ∈ S.complete R) (v : V ∈ S.cols) (ne : U ≠ V) {Y : Finset P} (y : Y ∈ D) :
    ∑ l ∈ R, S.marksIn V Y l = 2 := by
  obtain ⟨b,hb,s,j,p⟩ := S.one_per_column hr v
  obtain ⟨A⟩ := Q.parts.small _ y
  have ha := (Q.lines _ y _ v).1
  have n := S.split_axis hr Q.quad.u v ne ha hb k g j p
  have a := (Q.lines _ y _ v).mod_three A v hb p
  rw [cost,ite_eq_right n] at a
  have f := mark_sum hr A v hb j p
  omega

theorem six_marks (hr : R ∈ S.candidates) (g : t ∈ S.bundle U o) (k : t ∈ S.complete R) :
    ∑ l ∈ R, Q.weight3 l = 6 := by
  unfold weight3
  rw [sum_add_distrib,sum_add_distrib,Q.side_sum hr g k Q.quad.v Q.quad.uv Q.i,
    Q.side_sum hr g k Q.quad.w Q.quad.uw Q.j,Q.side_sum hr g k Q.quad.x Q.quad.ux Q.h]

theorem double_turn (hr : R ∈ S.candidates) (d : 2 ≤ (Q.pickup R).card) :
    (Q.turn.pickup R).card = 2 := by
  obtain ⟨s,t,k,g,_⟩ := Q.forced hr d
  have e := Q.balance (S.row_set hr).1
  rw [Q.six_marks hr g k,Q.turn.six_marks hr g k,s] at e
  omega

noncomputable def inside (B : Finset (L × L)) := by
  classical
  exact B.filter fun p => Q.inSquare p.1 ∧ Q.inSquare p.2

theorem local_pairs (hr : R ∈ S.candidates) :
    Q.inside (TD.pairsOf (S.complete R)) = TD.pairsOf (Q.pickup R) := by
  classical
  have eq (l) : l ∈ Q.pickup R ↔ l ∈ S.complete R ∧ Q.inSquare l := by
    constructor
    · intro h
      obtain ⟨i,v,w,x,u⟩ := mem_filter.mp h
      exact ⟨mem_union_left _ i,(S.row_set hr).1 i,u,v,w,x⟩
    rintro ⟨i,k⟩
    exact Q.picks (complete_row i k.1) k
  ext ⟨l,m⟩
  rw [inside,mem_filter,TD.pair_iff,TD.pair_iff,eq,eq]
  tauto

theorem same_count (hr : R ∈ S.candidates) :
    (Q.inside (TD.pairsOf (S.complete R))).card =
      (Q.turn.inside (TD.pairsOf (S.complete R))).card := by
  rw [Q.local_pairs hr,Q.turn.local_pairs hr]
  have a := pairs_count (Q.pickup R)
  have b := pairs_count (Q.turn.pickup R)
  by_cases d : 2 ≤ (Q.pickup R).card
  · rw [(Q.forced hr d).1] at a
    rw [Q.double_turn hr d] at b
    omega
  have n : ¬ 2 ≤ (Q.turn.pickup R).card := by
    intro e
    have r := Q.turn.double_turn hr e
    have p := Q.turn.turn.double_turn hr r.ge
    exact d p.ge
  have small (B : Finset L) (h : ¬ 2 ≤ B.card) : (TD.pairsOf B).card = 0 := by
    have c := pairs_count B
    rcases (show B.card = 0 ∨ B.card = 1 by omega) with v|v <;> rw [v] at c <;> omega
  rw [small _ d,small _ n]

theorem split_count {B C : Finset (L × L)} (h : B ⊆ C) :
    (Q.inside (C \ B)).card + (Q.inside B).card = (Q.inside C).card := by
  classical
  have e : Q.inside (C \ B) = Q.inside C \ Q.inside B := by
    ext x
    simp only [inside,mem_filter,mem_sdiff]
    tauto
  have sub : Q.inside B ⊆ Q.inside C := by unfold inside; exact filter_subset_filter _ h
  rw [e,card_sdiff_of_subset sub]
  exact Nat.sub_add_cancel (card_le_card sub)

def BalancedTargets : Prop :=
  (Q.inside S.targets).card = (Q.turn.inside S.targets).card

theorem balanced_targets (h : ¬ S.Rejected) : Q.BalancedTargets := by
  classical
  let pivot : ExactCover.Pivot (L × L) := fun _ v => ⟨v.choose,v.choose_spec⟩
  obtain ⟨v,k⟩ := nonempty_iff_ne_empty.mpr (show S.search pivot ≠ ∅ from fun e => h ⟨pivot,e⟩)
  have total {n m : ℕ} {B} (p : ExactCover.Pick S.pool (fun _ => 0) n B m) :
      (Q.inside B).card = (Q.turn.inside B).card := by
    induction p with
    | stop => simp [inside]
    | take a b _ ih =>
      obtain ⟨R,r,rfl⟩ := mem_image.mp a
      rw [← Q.split_count b,← Q.turn.split_count b,ih,Q.same_count r]
  exact total (ExactCover.pick pivot k)

end TD.Skeleton.Selection

def CyclicCases (P L : Type*) [DecidableEq P] [DecidableEq L] : Prop :=
  ∀ T : TD P L, ∀ S : T.Skeleton, S.Regular → ∀ U D,
    T.Pieces S.extra U D → T.Squares S.extra U D → ∀ o ∈ S.axisPts,
      (∀ Y ∈ D, ∀ V ∈ S.cols, S.Straight Y V o) →
      (∀ Q : S.Selection U D o, Q.Matching ∧ Q.BalancedTargets) → S.Rejected

theorem parallel_of_cyclic (h : CyclicCases P L) : ParallelCases P L := by
  apply parallel_of_matching
  intro T S reg U D pieces squares o a lines matchingTest
  by_contra n
  exact n (h T S reg U D pieces squares o a lines fun Q => ⟨matchingTest Q,Q.balanced_targets n⟩)

end TomarPencil
