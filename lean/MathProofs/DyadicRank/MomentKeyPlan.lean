import MathProofs.DyadicRank.MomentKeyPalette

/-! One list of codes per split, shared across all choices of roles.
Count table and list transfers, including clearing the scratch bits.
The implicit traversal stack and physical storage remain separate. -/
noncomputable section
namespace DyadicRank.MomentKey
open Finset
variable {n : ℕ}

inductive Plan (n : ℕ)
  | tip (s : Finset (Fin n))
  | fork (D : Book n) (S : Finset (Key n)) (l r : Plan n)

def plan : ℕ → List (Fin n) → (ℕ → Book n) → Plan n × ℕ
  | 0, vs, _ => (.tip vs.toFinset,vs.length+1)
  | d+1, vs, P =>
    let Q := fun j => P (j+1)
    let l := plan d (left vs) Q
    let r := plan d (right vs) Q
    let b := scan (P 0) vs
    (.fork (P 0) b.items.toFinset l.1 r.1,
      l.2+r.2+(3*vs.length+4*b.items.length+1))

def visits (d m : ℕ) := (7*d+1)*m+10*2^d-5

theorem plan_cost (d : ℕ) (vs : List (Fin n)) (P : ℕ → Book n) :
    (plan d vs P).2 ≤ visits d vs.length := by
  induction d generalizing vs P with
  | zero =>
    change vs.length+1 ≤ (7*0+1)*vs.length+10*2^0-5
    omega
  | succ d ih =>
    let Q := fun j => P (j+1)
    have hl := ih (left vs) Q
    have hr := ih (right vs) Q
    have ht : (left vs).length+(right vs).length = vs.length := by
      rw [← List.length_append,join]
    have hk := scan_length (P 0) vs
    rw [plan]
    refine (Nat.add_le_add_right (Nat.add_le_add hl hr) _).trans ?_
    have hp : 0 < 2^d := by positivity
    unfold visits
    rw [pow_succ,show (7*(d+1)+1)*vs.length =
      (7*d+1)*(left vs).length+(7*d+1)*(right vs).length+7*vs.length by
        rw [← Nat.mul_add,ht]; ring]
    omega

def planLimit (n h : ℕ) := (7*h+1)*n+10*((n+1)*2)

theorem plan_bound (o : Order (Fin n)) (P : ℕ → Book n) :
    (plan (depth o) o.vertices P).2 ≤ planLimit n (Batch.bits n) := by
  have hl : o.vertices.length = n := by
    rw [← List.toFinset_card_of_nodup o.nodup,o.covers,card_univ,Fintype.card_fin]
  refine (plan_cost _ _ _).trans ?_
  rw [visits,hl,planLimit]
  exact (Nat.sub_le _ _).trans (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.mul_le_mul_left _ (MomentLevel.level_le o))))
    (Nat.mul_le_mul_left _ (MomentShore.tree_rows o)))

end DyadicRank.MomentKey
