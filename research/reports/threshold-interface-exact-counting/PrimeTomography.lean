import Std
namespace PrimeTomography
def dot (l : List (Int × Int)) : Int :=
  l.foldr (fun (c, x) s => c * x + s) 0

theorem projectResidues (p : Int) (l : List (Int × Int)) :
    dot l % p = dot (l.map fun (c,x) => (c, x % p)) % p := by
  induction l with
  | nil => rfl
  | cons e tail ih =>
    rcases e with ⟨c,x⟩
    change (c*x + dot tail) % p =
      (c*(x%p) + dot (tail.map fun (a,b) => (a,b%p))) % p
    calc
      _ = ((c*x)%p + dot tail % p) % p := Int.add_emod _ _ _
      _ = ((c*(x%p))%p + dot (tail.map fun (a,b) => (a,b%p)) % p) % p := by
        rw [ih, Int.mul_emod c x p, Int.mul_emod c (x%p) p, Int.emod_emod]
      _ = _ := (Int.add_emod _ _ _).symm

theorem numerator (k : Nat) :
    (k+1)*(k+1) = k*(k+2)+1 := by
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
  omega

theorem positiveFibonacciGap (a : Nat → Nat)
    (mono : ∀ i, a i ≤ a (i+1)) (rec : ∀ i, a (i+1) + a i ≤ a (i+2)) (i : Nat) :
    ∀ t, 2^t * a i ≤ a (i+2*t) := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have h : 2 * a (i+2*t) ≤ a (i+2*t+2) := by
      have h1 := rec (i+2*t)
      have h2 := mono (i+2*t)
      omega
    have hb := Nat.mul_le_mul_left 2 ih
    rw [Nat.pow_succ, Nat.mul_comm (2^t) 2, Nat.mul_assoc]
    have hj : i+2*(t+1) = i+2*t+2 := by omega
    rw [hj]
    exact Nat.le_trans hb h

#print axioms projectResidues
#print axioms numerator
#print axioms positiveFibonacciGap
end PrimeTomography
