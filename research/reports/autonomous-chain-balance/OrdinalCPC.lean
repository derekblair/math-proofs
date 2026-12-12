
import Lean
namespace OrdinalCPC

theorem opposed_products (A B C D : Nat) (h1 : B ≤ A) (h2 : C ≤ D) :
    A*C + B*D ≤ A*D + B*C := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le h2
  simp only [Nat.add_mul, Nat.mul_add]
  omega

structure Column where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def good (p q : Column) : Prop :=
  q.a*p.b ≤ p.a*q.b ∧ p.c*q.d ≤ p.d*q.c

def u (p : Column) := p.a*p.c
def v (p : Column) := p.a*p.d
def w (p : Column) := p.b*p.c
def z (p : Column) := p.b*p.d

theorem one_eq (p : Column) : u p * z p = v p * w p := by
  simp [u,v,w,z,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

theorem pair_le (p q : Column) (h : good p q) :
    u p*z q + u q*z p ≤ v p*w q + v q*w p := by
  have H := opposed_products (p.a*q.b) (q.a*p.b) (p.c*q.d) (p.d*q.c) h.1 h.2
  simpa [u,v,w,z,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using H

def su (xs : List Column) := (xs.map u).sum
def sv (xs : List Column) := (xs.map v).sum
def sw (xs : List Column) := (xs.map w).sum
def sz (xs : List Column) := (xs.map z).sum

theorem cross_head (p : Column) (xs : List Column) (h : ∀ q ∈ xs, good p q) :
    u p*sz xs + su xs*z p ≤ v p*sw xs + sv xs*w p := by
  induction xs with
  | nil => simp [su, sv, sw, sz]
  | cons q qs ih =>
    have hq := pair_le p q (h q (by simp))
    have ht := ih (by intro t ht; exact h t (by simp [ht]))
    simp only [su, sv, sw, sz, List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_mul] at *
    omega

theorem compose (xs : List Column) (h : xs.Pairwise good) :
    su xs * sz xs ≤ sv xs * sw xs := by
  induction xs with
  | nil => simp [su,sv,sw,sz]
  | cons p ps ih =>
    have H := List.pairwise_cons.mp h
    have cross := cross_head p ps H.1
    have tail := ih H.2
    have one := one_eq p
    simp only [su,sv,sw,sz,List.map_cons,List.sum_cons,Nat.mul_add,Nat.add_mul] at *
    omega

def f (a b : Nat) : Nat :=
  match a,b with
  | 0,0 => 4
  | 0,1 => 2
  | 0,2 => 1
  | 1,0 => 6
  | 1,1 => 3
  | 2,0 => 1
  | _,_ => 0

def g (a b : Nat) : Nat :=
  (if a=0 then 0 else a*f (a-1) b) +
  (if b=0 then 0 else b*f a (b-1)) + (4-a-b)*f a b

def rot (t a b : Nat) : Nat :=
  if a+b>2 then 0 else
  match t with | 0 => f a b | 1 => f a (2-a-b) | _ => f (2-a-b) a

theorem barrier_cpc :
  ∀ (t a b i j : Fin 3), a < i → b < j →
    rot t i b * rot t a j ≥ rot t a b * rot t i j := by decide

theorem barrier_lc :
  ∀ (t a b : Fin 3), (a.val > 0 →
    rot t a b ^2 ≥ rot t (a.val-1) b * rot t (a.val+1) b) ∧
    (b.val > 0 → rot t a b ^2 ≥ rot t a (b.val-1) * rot t a (b.val+1)) := by decide

theorem barrier_after_shuffle :
    g 1 0 * g 0 1 < g 0 0 * g 1 1 := by decide

#print axioms compose
#print axioms barrier_cpc
#print axioms barrier_lc
#print axioms barrier_after_shuffle

theorem family_gap (m : Nat) :
  (m+1)^2 * 4 * ((m+1)^3+2*(m+1)^2+(m+1)) =
    ((m+1)^2+3*(m+1)^3)*((m+1)^2+3*(m+1)) + (m+1)^3*m^2 := by
  grind

theorem family_failure (m : Nat) (hm : 0 < m) :
  ((m+1)^2+3*(m+1)^3)*((m+1)^2+3*(m+1)) <
  (m+1)^2 * 4 * ((m+1)^3+2*(m+1)^2+(m+1)) := by
  rw [family_gap]
  have hp : 0 < (m+1)^3*m^2 := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hm)
  omega

#print axioms family_gap
#print axioms family_failure

end OrdinalCPC
