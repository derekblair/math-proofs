import MathProofs.DyadicRank.StoredChainBody

/-! For a fixed merged role, two scans of the distinct arcs plus
one diagonal provide all values requested by the body. -/
namespace DyadicRank.StoredChain
open Finset Tape Tape.Formula
open Route (Input)
open Sieve.Pinned.Discovery (keys prepare)
variable {n p : ℕ}

theorem collect_le (t : Fin (boxes p)) (l : List (Fin n)) :
    (collect (headRow n p t) l).size ≤ 1+l.length*(3*p) := by
  rw [size_collect]
  apply Nat.add_le_add_left
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (head_spec t x).2

def segment (n e p : ℕ) (b : Bool) := n+(e+n*(if b then 1 else 0))*(3*p)

theorem segment_le (N : Input n) (b : Bool) (t : Fin (boxes p)) :
    (∑ x, (table (prepare N).1 p (cell b t x)).size) ≤ segment n (edges N) p b := by
  let d := if b then 1 else 0
  have hx (x : Fin n) : (table (prepare N).1 p (cell b t x)).size ≤
      1+((keys (prepare N).1 x).length+d)*(3*p) := by
    rw [at_cell]
    refine (collect_le t _).trans_eq ?_
    cases b <;> simp [images,d]
  refine (sum_le_sum (s := univ) (fun x _ => hx x)).trans_eq ?_
  rw [sum_add_distrib,← sum_mul,sum_add_distrib]
  simp only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,Nat.mul_one,segment,edges,d]

theorem side_le (N : Input n) (p : ℕ) (b : Bool) :
    (∑ j : Fin (boxes p*n), (table (prepare N).1 p (b,j)).size) ≤
      boxes p * segment n (edges N) p b := by
  let e : Fin (boxes p) × Fin n ≃ Fin (boxes p*n) := finProdFinEquiv
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  refine (sum_le_sum (s := univ) (fun t _ => segment_le N b (p := p) t)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]

def stock (n e p : ℕ) := boxes p*(2*n+(2*e+n)*(3*p))

theorem table_size (N : Input n) (p : ℕ) :
    (∑ c, (table (prepare N).1 p c).size) ≤ stock n (edges N) p := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  refine (Nat.add_le_add (side_le N p _) (side_le N p _)).trans_eq ?_
  simp only [segment,stock,Bool.false_eq_true,ite_false,ite_true]
  <;> ring

end DyadicRank.StoredChain
