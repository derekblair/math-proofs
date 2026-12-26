import MathProofs.ATSPCore.Enumerate

/-! All-subset and exact-size streams, including pruned calls.
The local mask cost uses the same budget as midpoint splitting. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

def allSub (c : Arithmetic b) (d : ℕ) : List X → (Finset X → Run (Scalar b)) → Run (Scalar b)
  | [], f => Run.pre d d (f ∅)
  | x::l, f => Run.pre d d (joinNet c.least (allSub c d l f)
      (allSub c d l fun A => f (insert x A)))

def allCap (m b d p : ℕ) := d+p+m*(d+unitCost b)

theorem all_bound (c : Arithmetic b) (d : ℕ) (l : List X) (f : Finset X → Run (Scalar b))
    (g : Finset X → Option ℤ) (pos : 1 ≤ w)
    (h : ∀ A, FitsRun (f A) (g A) w p) :
    FitsRun (allSub c d l f) (Stream.subsets l g) (2^l.length*w) (allCap l.length b d p) := by
  induction l generalizing f g with
  | nil =>
    simp only [allSub,Stream.subsets,allCap,List.length_nil,pow_zero,one_mul,zero_mul,add_zero]
    exact (h _).pay pos _
  | cons x l ih =>
    have a := ih f g h
    have z := ih (fun A => f (insert x A)) (fun A => g (insert x A)) (fun _ => h _)
    rw [allSub,Stream.subsets,List.length_cons]
    have enough := factor (positive_mul (Nat.one_le_pow _ 2 (by decide)) pos :
      1 ≤ 2^(l.length+1)*w) (d+unitCost b)
    have cap : allCap (l.length+1) b d p = allCap l.length b d p + (d+unitCost b) := by
      rw [allCap,Nat.succ_mul,← add_assoc]; rfl
    rw [cap]
    apply ((Models.best a z c).pre d d).mono
    · rw [mul_add,pow_succ',mul_assoc 2,two_mul,add_mul _ _ (allCap ..)]
      rw [pow_succ',mul_assoc 2,two_mul] at enough
      have : scalarTicks b ≤ unitCost b := Nat.le_add_left ..
      omega
    rw [max_self]
    unfold unitCost
    omega

def pickFee (n b : ℕ) := (1+2*n)*splitFee n b

theorem pick_bound (c : Arithmetic b) (S : Finset X) (k : ℕ)
    (f : Finset X → Run (Scalar b)) (g : Finset X → Option ℤ)
    (size : S.card ≤ n) (valid : k ≤ S.card) (pos : 1 ≤ w)
    (h : ∀ A ⊆ S, A.card = k → FitsRun (f A) (g A) w p) :
    FitsRun (select c n S.toList k f) (Stream.choose S.toList k g)
      (S.card.choose k*w) (pickFee n b+p) := by
  rw [Stream.choose_eq]
  apply (select_bound c n S k f g h).mono
  · rw [mul_add,mul_assoc _ w p]
    apply Nat.add_le_add_right
    have le : 1 ≤ S.card.choose k := Nat.choose_pos valid
    unfold pickFee
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    apply (Stream.nodes_bound _ _).trans
    rw [mul_add _ 1,mul_one]
    apply Nat.add_le_add (le.trans (factor pos _ |>.trans_eq (Nat.mul_comm ..)))
    rw [mul_comm (2*S.card)]
    exact Nat.mul_le_mul (factor pos _ |>.trans_eq (Nat.mul_comm ..)) (Nat.mul_le_mul_left _ size)
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

end ATSPCore.Meter
