import MathProofs.PrototypeMotifs.Spread
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-! A product may use local integer weights and test equality of fields
at any two positions. Positions range over the host independently. -/
namespace PrototypeMotifs
open Finset
variable {V : Type} {n m : ℕ}

def test (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

@[simp] theorem test_bound (p : Prop) [Decidable p] : (test p).natAbs ≤ 1 := by
  unfold test; split <;> decide

inductive Gate (V : Type) (n : ℕ)
  | fixed (a : ℤ)
  | localW (i : Fin n) (w : V → ℤ)
  | same (i j : Fin n) (f g : V → V)

abbrev Term (V : Type) (n : ℕ) := List (Gate V n)
abbrev Poly (V : Type) (n : ℕ) := List (Term V n)

def Reads (A : Fields V) (f : V → V) := ∀ x, f x ∈ A x

def Gate.OK (A : Fields V) (m : ℕ) : Gate V n → Prop
  | .fixed a => a.natAbs ≤ m
  | .localW _ w => ∀ x, (w x).natAbs ≤ m
  | .same _ _ f g => Reads A f ∧ Reads A g

def Fits (A : Fields V) (m : ℕ) (t : Term V n) := ∀ a ∈ t, a.OK A m

variable [DecidableEq V]

def Gate.val (y : Fin n → V) : Gate V n → ℤ
  | .fixed a => a
  | .localW i w => w (y i)
  | .same i j f g => test (f (y i) = g (y j))

def evalT (y : Fin n → V) (t : Term V n) := (t.map (Gate.val y)).prod
def evalP (y : Fin n → V) (P : Poly V n) := (P.map (evalT y)).sum

@[simp] theorem consT (y : Fin n → V) (a : Gate V n) (t : Term V n) :
    evalT y (a::t) = a.val y * evalT y t := by simp [evalT]

@[simp] theorem appT (y : Fin n → V) (a b : Term V n) :
    evalT y (a ++ b) = evalT y a * evalT y b := by simp [evalT]

@[simp] theorem appP (y : Fin n → V) (a b : Poly V n) :
    evalP y (a ++ b) = evalP y a + evalP y b := by simp [evalP]

/-- A field test involving the first variable and one remaining variable. -/
structure Tie (V : Type) (n : ℕ) where
  i : Fin n
  src : V → V
  dst : V → V

def Tie.val (x : V) (y : Fin n → V) (t : Tie V n) := test (t.src x = t.dst (y t.i))
def tests (x : V) (y : Fin n → V) (s : List (Tie V n)) := (s.map (Tie.val x y)).prod

structure Parts (V : Type) (n : ℕ) where
  w : V → ℤ
  ties : List (Tie V n)
  rest : Term V n

def detach : Term V (n+1) → Parts V n
  | [] => ⟨fun _ => 1,[],[]⟩
  | a::t =>
    let p := detach t
    match a with
    | .fixed z => {p with rest := .fixed z :: p.rest}
    | .localW 0 f => {p with w := fun x => f x * p.w x}
    | .localW ⟨i+1,h⟩ f => {p with rest := .localW ⟨i,by omega⟩ f :: p.rest}
    | .same 0 0 f g => {p with w := fun x => test (f x = g x) * p.w x}
    | .same 0 ⟨j+1,h⟩ f g => {p with ties := ⟨⟨j,by omega⟩,f,g⟩ :: p.ties}
    | .same ⟨i+1,h⟩ 0 f g => {p with ties := ⟨⟨i,by omega⟩,g,f⟩ :: p.ties}
    | .same ⟨i+1,h⟩ ⟨j+1,l⟩ f g =>
      {p with rest := .same ⟨i,by omega⟩ ⟨j,by omega⟩ f g :: p.rest}

theorem detach_val (t : Term V (n+1)) (x : V) (y : Fin n → V) :
    evalT (Fin.cons x y) t =
      (detach t).w x * tests x y (detach t).ties * evalT y (detach t).rest := by
  induction t with
  | nil => simp [detach,tests,evalT]
  | cons a t ih =>
    rw [consT,ih]
    have step (i : ℕ) (h : i+1 < n+1) :
        Fin.cons (α := fun _ => V) x y ⟨i+1,h⟩ = y ⟨i,by omega⟩ := rfl
    rcases a with z|⟨⟨_|i,h⟩,f⟩|⟨⟨_|i,h⟩,⟨_|j,l⟩,f,g⟩ <;>
      simp [Gate.val,detach,tests,Tie.val,step,test,eq_comm] <;> ring

structure Detached (A : Fields V) (m k : ℕ) (p : Parts V n) : Prop where
  size : p.rest.length + p.ties.length ≤ k
  weight : ∀ x, (p.w x).natAbs ≤ m^k
  rest : Fits A m p.rest
  ties : ∀ a ∈ p.ties, Reads A a.src ∧ Reads A a.dst

theorem detach_ok {A : Fields V} (hm : 1 ≤ m) {t : Term V (n+1)} (h : Fits A m t) :
    Detached A m t.length (detach t) := by
  induction t with
  | nil => rw [detach]; exact ⟨by simp,by simp,by simp [Fits],by simp⟩
  | cons a t ih =>
    obtain ⟨s,w,r,q⟩ := ih fun _ e => h _ (List.mem_cons_of_mem _ e)
    have u := h a (by simp)
    have more (x) := (w x).trans (Nat.pow_le_pow_right hm (Nat.le_succ _))
    have mul (x) (z : ℤ) (e : z.natAbs ≤ m) : (z * (detach t).w x).natAbs ≤ m^(t.length+1) := by
      rw [Int.natAbs_mul,pow_succ']
      exact Nat.mul_le_mul e (w x)
    rcases a with z|⟨⟨_|i,h⟩,f⟩|⟨⟨_|i,h⟩,⟨_|j,l⟩,f,g⟩ <;>
      simp only [detach,Gate.OK,List.length_cons] at u ⊢ <;>
      refine ⟨by dsimp; omega,?_,?_,?_⟩
    all_goals first
      | exact more
      | exact fun x => mul x _ (u x)
      | exact fun x => mul x _ ((test_bound _).trans hm)
      | exact r
      | exact q
      | intro b hb; rcases List.mem_cons.mp hb with rfl|e
        · first | exact u | exact And.symm u
        · first | exact q _ e | exact r _ e

end PrototypeMotifs
