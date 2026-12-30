import MathProofs.HasseJump.AnnotationSparseFork

/-! # Summing candidate counts over the entire term

Charge one unit per initial choice or input to a unary or binary report
transition. Products of child sizes can be charged across the cut.
This measure excludes the work inside each transition and in grouping.
-/

namespace HasseJump.Clique.Verifier.Sparse
open Term Finset

def factor (k : ℕ) : ℕ := 4 + reportSize k + reportSize k * reportSize k * 2 ^ (2 * (k*k))

private theorem budget (a b m n c : ℕ) (le : m ≤ a) :
    c * (a * (m+1)) + c * (b * (n+1)) + c * ((m+1) * (n+1)) ≤
    c * ((a+b+1) * (m+n+1)) := by
  rw [← Nat.mul_add,← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have gap : m*n ≤ a*n + b*m := (Nat.mul_le_mul_right n le).trans (Nat.le_add_right _ _)
  calc
    _ = a * (m+1) + b * (n+1) + (m+n+1) + m*n := by ring
    _ ≤ a * (m+1) + b * (n+1) + (m+n+1) + (a*n + b*m) := Nat.add_le_add_left gap _
    _ = _ := by ring

private theorem fork_charge (k m n : ℕ) :
    reportSize k * (m+1) * (reportSize k * (n+1)) * 2 ^ (2 * (k*k)) ≤
      factor k * ((m+1) * (n+1)) := by
  calc
    _ = reportSize k * reportSize k * 2 ^ (2 * (k*k)) * ((m+1) * (n+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ (4 + reportSize k))

variable {V K : Type}

private theorem leaves [DecidableEq V] (t : Term V K) : t.verts.card ≤ t.nodes := by
  induction t with
  | empty i => exact Nat.zero_le _
  | leaf v i => simp [verts,nodes]
  | fork l r il ir =>
    rw [verts,nodes]
    exact (card_union_le _ _).trans ((Nat.add_le_add il ir).trans (Nat.le_add_right _ _))
  | paint i j t ih => exact ih.trans (Nat.le_add_right _ _)
  | link i j t ih => exact ih.trans (Nat.le_add_right _ _)

variable [DecidableEq K] [Fintype K]

/-- Initial choices are charged even when the prefix rules them out. -/
def trials (ks : List K) : Term V K → List Bool → ℕ
  | .empty _, _ => 1
  | .leaf _ _, _ => 4
  | .paint _ _ t, p => trials ks t p + ((table ks t).query p).card
  | .link _ _ t, p => trials ks t p + ((table ks t).query p).card
  | .fork l r, p =>
    let a := table ks l
    let b := table ks r
    let m := panel ks
    trials ks l p + trials ks r (p.drop a.width) + (((a.prod b).prod (m.prod m)).query p).card

variable [DecidableEq V] {ks : List K}

private theorem unary_charge (all : ∀ i, i ∈ ks) {t : Term V K} (valid : t.Valid)
    (p : List Bool) (ih : trials ks t p ≤ factor (Fintype.card K) * (t.nodes * (t.verts.card+1))) :
    trials ks t p + ((table ks t).query p).card ≤
      factor (Fintype.card K) * ((t.nodes+1) * (t.verts.card+1)) := by
  have le : reportSize (Fintype.card K) ≤ factor (Fintype.card K) :=
    (Nat.le_add_left _ 4).trans (Nat.le_add_right _ _)
  rw [Nat.add_mul,one_mul,Nat.mul_add]
  exact Nat.add_le_add ih ((keys_bound all valid p).trans (Nat.mul_le_mul_right _ le))

theorem trials_bound (all : ∀ i, i ∈ ks) {t : Term V K} (valid : t.Valid) (p : List Bool) :
    trials ks t p ≤ factor (Fintype.card K) * (t.nodes * (t.verts.card+1)) := by
  have four : 4 ≤ factor (Fintype.card K) :=
    (Nat.le_add_right 4 (reportSize (Fintype.card K))).trans (Nat.le_add_right _ _)
  induction t generalizing p with
  | empty i =>
    rw [trials,nodes,verts,card_empty,zero_add,one_mul,mul_one]
    exact (show 1 ≤ 4 by decide).trans four
  | leaf v i =>
    rw [trials,nodes,verts,card_singleton,one_mul,Nat.mul_add,mul_one]
    exact four.trans (Nat.le_add_right _ _)
  | paint i j t ih => exact unary_charge (t := t) all valid p (ih valid p)
  | link i j t ih => exact unary_charge (t := t) all valid.1 p (ih valid.1 p)
  | fork l r il ir =>
    rw [trials,nodes,verts,card_union_of_disjoint (disjoint_left.mpr (fun x => valid.2.2 x))]
    have step := (fork_bound all valid.1 valid.2.1 p).trans (fork_charge _ _ _)
    exact (Nat.add_le_add (Nat.add_le_add (il valid.1 p)
      (ir valid.2.1 (p.drop (table ks l).width))) step).trans (budget _ _ _ _ _ (leaves l))

end HasseJump.Clique.Verifier.Sparse
