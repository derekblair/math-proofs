import MathProofs.HasseJump.AnnotationProgramBounds
import MathProofs.HasseJump.BinarySchedule

/-! # Evaluating a ledger by lists of binary coefficients

Only a linear functional of each list has to agree with the ledger.
The list may have duplicates, unused keys and zeros. This permits a
dense grid at the boundaries and ungrouped products within a node.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense
open Binary (Word value)
open CountProgram.Guarded (allows)
open Circuit (guardBits guard_eq)
open Finset

abbrev Entries (A : Type) := List (A × Word)

def Same (d a b : ℕ) : Prop := Int.ModEq ((2^d : ℕ) : ℤ) (a : ℤ) (b : ℤ)

variable {d a b c e : ℕ}

theorem Same.refl (d a : ℕ) : Same d a a := by
  simp only [Same,Int.ModEq.refl]

theorem Same.trans (h : Same d a b) (g : Same d b c) : Same d a c :=
  Int.ModEq.trans h g

theorem Same.add (h : Same d a b) (g : Same d c e) : Same d (a+c) (b+e) := by
  unfold Same
  rw [Nat.cast_add,Nat.cast_add]
  exact Int.ModEq.add h g

theorem Same.mul (h : Same d a b) (g : Same d c e) : Same d (a*c) (b*e) := by
  unfold Same
  rw [Nat.cast_mul,Nat.cast_mul]
  exact Int.ModEq.mul h g

variable {A B I : Type}

def dot (xs : Entries A) (f : A → ℕ) :=
  (xs.map fun x => value x.2 * f x.1).sum

def Models (d : ℕ) (xs : Entries A) (l : Ledger A) (p : Word) : Prop :=
  ∀ f, Same d (dot xs f) (l.eval p f)

def send (xs : Entries A) (g : A → B) : Entries B :=
  xs.map fun x => (g x.1,x.2)

def cross (d : ℕ) (xs : Entries A) (ys : Entries B) : Entries (A × B) :=
  (xs.product ys).map fun z => ((z.1.1,z.2.1),CountWord.times d z.1.2 z.2.2)

noncomputable def literals [Fintype I] (w : Word) (o : ℕ) (bits : I → Word)
    (key : I → A) : Entries A :=
  (univ : Finset I).toList.map fun i =>
    (key i,[allows w (guardBits o (bits i))])

theorem models_literals [Fintype I] [DecidableEq A] (d n : ℕ) (w : Word) (o : ℕ)
    (bits : I → Word) (key : I → A) :
    Models d (literals w o bits key) (Ledger.literal n bits key) (w.drop o) := by
  classical
  intro f
  rw [dot,literals,List.map_map,← List.sum_toFinset _ (nodup_toList _),
    toList_toFinset,Ledger.eval_literal]
  suffices (∑ i, value [allows w (guardBits o (bits i))] * f (key i)) =
      ∑ i, if Ledger.fits (w.drop o) (bits i) then f (key i) else 0 by
    rw [← this]
    exact Same.refl _ _
  apply sum_congr rfl
  intro i _
  rw [guard_eq]
  cases Ledger.fits (w.drop o) (bits i) <;> simp [Binary.value]

variable {xs : Entries A} {ys : Entries B} {l : Ledger A} {r : Ledger B} {p : Word}

theorem Models.send [DecidableEq B] (h : Models d xs l p) (g : A → B) :
    Models d (Dense.send xs g) (l.map g) p := by
  intro f
  rw [Ledger.eval_map,dot,Dense.send,List.map_map]
  exact h (fun x => f (g x))

private theorem mul_dot (d : ℕ) (x : A × Word) (ys : Entries B) (f : A × B → ℕ) :
    Same d (dot (cross d [x] ys) f) (value x.2 * dot ys (fun y => f (x.1,y))) := by
  have eq (w : Word) :
      Same d (value (CountWord.times d x.2 w)) (value x.2 * value w) := by
    unfold Same
    rw [Nat.cast_mul]
    exact CountWord.times_spec (k := d) (x := x.2) (y := w)
      (a := (value x.2 : ℤ)) (b := (value w : ℤ))
      (Same.refl d (value x.2)) (Same.refl d (value w))
  induction ys with
  | nil =>
    simp only [cross,dot,List.product,List.flatMap_cons,List.flatMap_nil,List.map_nil,
      List.append_nil,List.sum_nil,mul_zero]
    exact Same.refl _ _
  | cons y ys ih =>
    simp only [dot,cross,List.product,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.map_cons,List.sum_cons] at ih ⊢
    rw [Nat.mul_add,← Nat.mul_assoc]
    exact ((eq y.2).mul (Same.refl _ _)).add ih

theorem Models.cross [DecidableEq A] [DecidableEq B] (h : Models d xs l p)
    (g : Models d ys r (p.drop l.width)) :
    Models d (Dense.cross d xs ys) (l.prod r) p := by
  intro f
  rw [Ledger.eval_prod]
  refine Same.trans ?_ (h (fun x => r.eval (p.drop l.width) (fun y => f (x,y))))
  clear h
  induction xs with
  | nil => exact Same.refl _ _
  | cons x xs ih =>
    have first := (mul_dot d x ys f).trans
      ((Same.refl d (value x.2)).mul (g (fun y => f (x.1,y))))
    have split : Dense.cross d (x :: xs) ys =
        Dense.cross d [x] ys ++ Dense.cross d xs ys := by
      simp only [Dense.cross,List.product,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.map_append]
    rw [split]
    simp only [dot,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at first ih ⊢
    exact first.add ih

end HasseJump.Clique.Verifier.Sparse.Dense
