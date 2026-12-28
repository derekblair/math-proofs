import MathProofs.HasseJump.WeightedTable
import MathProofs.HasseJump.AnnotationSparseSize

/-! # Register space, candidate transitions and intermediate scores

The cardinality bound is polynomial in the vertex count for each
fixed palette. It is independent of the range of the input weights.
Candidate counts do not charge operations inside a transition or pruning.
-/

namespace HasseJump.Clique.Verifier.Weighted
open Term Finset

def limit (n k : ℕ) := Sparse.reportSize k * (n+1)^(k*2)

private theorem size_pos (d m : ℕ) : 0 < Sparse.size d m := by
  cases d with
  | zero => exact Nat.pow_pos (by decide : 0 < 2)
  | succ d => exact Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.pow_pos (by decide : 0 < 2))

variable {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype K] [Fintype V]

theorem table_bound (xs : List V) (w : V × V → ℕ) (t : Term V K) :
    (table xs w t).card ≤ limit (Fintype.card V) (Fintype.card K) := by
  have h := Sparse.card_report K
  have pos : 0 < Nat.card (Sparse.Report K) := by
    rw [h,Sparse.reportSize]
    exact Nat.mul_pos (size_pos _ _) (by decide)
  letI : Finite (Sparse.Report K) := (Nat.card_pos_iff.mp pos).2
  letI := Fintype.ofFinite (Sparse.Report K)
  rw [Nat.card_eq_fintype_card] at h
  rw [← card_image_of_injOn (table_unique xs w t)]
  refine (card_le_univ _).trans_eq ?_
  rw [Key,Fintype.card_prod,h]
  simp only [Bank,Fintype.card_fun,Fintype.card_option,
    Fintype.card_bool,← pow_mul,limit]

def work (n k : ℕ) := 4 + limit n k + limit n k * limit n k * 2^(2*(k*k))

def trials (xs : List V) (w : V × V → ℕ) : Term V K → ℕ
  | .empty _ => 1
  | .leaf _ _ => 4
  | .paint _ _ t => trials xs w t + (table xs w t).card
  | .link _ _ t => trials xs w t + (table xs w t).card
  | .fork l r => trials xs w l + trials xs w r +
      (((table xs w l ×ˢ table xs w r) ×ˢ (univ : Finset (Panel K × Panel K))).card)

theorem trials_bound (xs : List V) (w : V × V → ℕ) (t : Term V K) :
    trials xs w t ≤ t.nodes * work (Fintype.card V) (Fintype.card K) := by
  let k := Fintype.card K
  let n := Fintype.card V
  have four : 4 ≤ work n k := (Nat.le_add_right 4 (limit n k)).trans (Nat.le_add_right _ _)
  have one : limit n k ≤ work n k := (Nat.le_add_left _ 4).trans (Nat.le_add_right _ _)
  induction t with
  | empty i => rw [trials,nodes,one_mul]; exact (by decide : 1 ≤ 4).trans four
  | leaf v i => rw [trials,nodes,one_mul]; exact four
  | paint i j t ih =>
    rw [trials,nodes,Nat.add_mul,one_mul]
    exact Nat.add_le_add ih ((table_bound xs w t).trans one)
  | link i j t ih =>
    rw [trials,nodes,Nat.add_mul,one_mul]
    exact Nat.add_le_add ih ((table_bound xs w t).trans one)
  | fork l r il ir =>
    have panels : Fintype.card (Panel K × Panel K) = 2^(2*(k*k)) := by
      simp only [Panel,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,← pow_mul]
      rw [two_mul,pow_add]
    rw [trials,nodes,Nat.add_mul,Nat.add_mul,one_mul,card_product,card_product,card_univ,panels]
    refine Nat.add_le_add (Nat.add_le_add il ir) ?_
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (table_bound xs w l)
      (table_bound xs w r))).trans (Nat.le_add_left _ (4 + limit n k))

omit [DecidableEq V] [Fintype V] in
theorem bill_bound {w : V × V → ℕ} {m : ℕ} (h : ∀ e, w e ≤ m)
    (A B : Finset V) (S : V → V → Bool) :
    bill w A B S ≤ A.card * (B.card * m) := by
  unfold bill
  refine (sum_le_card_nsmul _ _ (B.card * m) ?_).trans_eq (by rw [smul_eq_mul])
  intro x _
  refine (sum_le_card_nsmul _ _ m ?_).trans_eq (by rw [smul_eq_mul])
  intro y _
  split
  · exact h _
  · exact Nat.zero_le _

omit [Fintype V] in
theorem Draw.bound {xs : List V} {w : V × V → ℕ} {t : Term V K} {X : Type}
    {f : X → V} {s : Script K X} {z : Row V K} {m : ℕ}
    (d : Draw xs w t X f s z) (valid : t.Valid) (h : ∀ e, w e ≤ m) :
    z.2 ≤ t.verts.card * (t.verts.card * m) := by
  induction d with
  | empty i => exact Nat.zero_le _
  | leaf v i a b => exact Nat.zero_le _
  | paint i j _ ih => exact ih valid
  | link i j _ ih => exact ih valid.1
  | @fork l r _ _ _ _ _ _ a b p q _ _ il ir =>
    rw [verts,card_union_of_disjoint (disjoint_left.mpr (fun x => valid.2.2 x))]
    exact (Nat.add_le_add (Nat.add_le_add (il valid.1) (ir valid.2.1))
      (Nat.add_le_add
        (bill_bound h l.verts r.verts (crossing l r a.1.2 b.1.2 p))
        (bill_bound h r.verts l.verts (crossing r l b.1.2 a.1.2 q)))).trans_eq (by ring)

end HasseJump.Clique.Verifier.Weighted
