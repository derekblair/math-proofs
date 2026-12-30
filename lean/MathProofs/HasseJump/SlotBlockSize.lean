import MathProofs.HasseJump.SlotCompile

/-! # Width bounds on one numerical request

The two input supports can overlap completely. Their banked tokens
still occupy at most four positions per palette colour.
-/
namespace HasseJump.Clique.Slots.Syntax.Compiler
open Extrema Extrema.Program CountProgram Finset URMTreewidth
open scoped Classical
noncomputable section

variable {k n : ℕ} {s : Finset ℕ} {X Y : Pins}

theorem ports_bound (small : s ⊆ range k) (b : Bool) : (ports s b).card ≤ 2*k := by
  have h : s.card ≤ k := (card_le_card small).trans (card_range _).le
  rw [ports,card_product,card_univ,Fintype.card_bool,Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (card_image_le.trans h)

theorem order_bound (small : X.card ≤ 2*k) (n : ℕ) :
    (order X n).length ≤ Extrema.capacity n k := by
  let P : Measure Colour := fun _ => 0
  have h := row_bound X n P
  rw [record,List.length_map] at h
  rw [(order_perm X n).length_eq]
  refine h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul ?_ ?_))
  · exact (Nat.pow_le_pow_left (Nat.add_le_add_right small 1) _).trans
      (Nat.pow_le_pow_right (by omega) small)
  · exact Nat.pow_le_pow_right (by decide) small

theorem joint_bound (x : X.card ≤ 2*k) (y : Y.card ≤ 2*k) :
    Fintype.card (WeakOrder ↥(X ∪ Y)) ≤ (4*k+1)^(4*k) := by
  have h : (X ∪ Y).card ≤ 4*k := (card_union_le _ _).trans (by omega)
  exact (Sheets.order_bound _).trans
    ((Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _).trans
      (Nat.pow_le_pow_right (by omega) h))

private theorem one_child (x : X.card ≤ 2*k) (i : Row → Builder.Names) (f : Extrema.Test Colour) :
    (unaryLine (order X n) i f).length ≤ fanIn n k := by
  unfold unaryLine
  refine (single_bound (order X n) (fun u => signedPair (i u) (1,0) (f u.1 u.2))
    (fun _ => pair_bound _ _ _)).trans ((order_bound x n).trans ?_)
  unfold fanIn
  exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)

theorem instructions_bound {l r : Frame} (hl : l.2.toFinset ⊆ range k)
    (hr : r.2.toFinset ⊆ range k) (n : ℕ) (a : Node) (Z : Pins) (u : Row) :
    (instructions n a l r Z u).length ≤ fanIn n k := by
  have x := ports_bound hl a.1
  have y := ports_bound hr true
  by_cases tip : a.2.1 < 2
  · simp only [instructions,ite_eq_left tip,atom]
    exact (pair_bound _ _ _).trans ((show 1 ≤ 2 by decide).trans (Nat.le_add_left _ _))
  by_cases forked : a.2.1 = 2
  · have left := ports_bound hl false
    simp only [instructions,ite_eq_right tip,ite_eq_left forked]
    rw [(sortedLine_perm _).length_eq]
    apply (jointLine_bound _ _ _ _ _ _ _).trans
    refine (Nat.mul_le_mul (order_bound left n)
      (Nat.mul_le_mul (order_bound y n) (joint_bound left y))).trans ?_
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  simp only [instructions,ite_eq_right tip,ite_eq_right forked]
  split <;> exact one_child x _ _

def ValidBlock (n k : ℕ) (p : Plan) (u : Piece) : Prop :=
  let q := p ++ u.2.1
  u.1.toFinset ⊆ range k ∧ u.1.length ≤ k ∧
    Builder.Bounded q (fanIn n k) ∧ q.length ≤ p.length + 2*Extrema.capacity n k ∧
    u.2.2.length ≤ Extrema.capacity n k ∧
    ∀ e ∈ u.2.2, e.1 ≤ q.length+1 ∧ e.2 ≤ n

theorem rules_bound {p : Plan} (hp : Builder.Bounded p (fanIn n k))
    {l r : Frame} (hl : l.2.toFinset ⊆ range k) (hr : r.2.toFinset ⊆ range k) (a : Node) :
    ValidBlock n k p (rules (k,n,p.length,a,l,r)) := by
  let s := outputSet a.2 l.2.toFinset r.2.toFinset
  by_cases h : s ⊆ range k
  · let Z := ports s a.1
    let xs := order Z n
    let f := instructions n a l r Z
    have le : xs.length ≤ Extrema.capacity n k := order_bound (ports_bound h _) _
    have pos : 1 ≤ fanIn n k := (show 1 ≤ 2 by decide).trans (Nat.le_add_left _ _)
    have eq : rules (k,n,p.length,a,l,r) = (listing s,block p.length xs f) := by
      exact ite_eq_left h
    rw [eq]
    unfold ValidBlock
    dsimp only
    rw [append_block,block_tags,listing_set,listing_length]
    refine ⟨h,(card_le_card h).trans (card_range _).le,
      hp.batch_rows pos (instructions_bound hl hr n a Z),?_,?_,?_⟩
    · rw [Builder.batch_length]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 le) _
    · rw [List.length_map]
      exact le
    · intro e he
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
      have d : u.2 ∈ range (n+1) :=
        (mem_product.mp (mem_toList.mp ((order_perm Z n).mem_iff.mp hu))).2
      exact ⟨Nat.sub_le _ _,Nat.le_of_lt_succ (mem_range.mp d)⟩
  · have eq : rules (k,n,p.length,a,l,r) = ([],[],[]) := ite_eq_right h
    simp [eq,ValidBlock,hp]

end
end HasseJump.Clique.Slots.Syntax.Compiler
