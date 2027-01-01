import MathProofs.DyadicRank.PairProfiles

/-! Inject both endpoints together with the middle tuple. This lets
a single segment cover a whole rectangle of ordered endpoint pairs. -/
noncomputable section
namespace DyadicRank.MomentTwin
open Finset Tape.Formula Sieve.Pinned
open Tape (Formula)
variable {n p : ℕ} {R : Type} [CommRing R]

abbrev Expr (n p : ℕ) := Formula (Role p × Fin n)

def rows (u v : Fin n → Expr n p) (w : Fin p → Fin n → Expr n p) :
    Fin (p+2) → Fin n → Expr n p :=
  Fin.cons u (Fin.cons v w)

def Separate (x y : Fin n) (f : Fin p → Fin n) : Prop :=
  x ≠ y ∧ Function.Injective f ∧ ∀ i, f i ≠ x ∧ f i ≠ y

theorem separate_iff (x y : Fin n) (f : Fin p → Fin n) :
    Function.Injective (Fin.cons x (Fin.cons y f) : Fin (p+2) → Fin n) ↔ Separate x y f := by
  rw [Fin.cons_injective_iff,Fin.cons_injective_iff]
  constructor
  · rintro ⟨hx,hy,hf⟩
    exact ⟨fun e => hx ⟨0,by rw [Fin.cons_zero,e]⟩,hf,fun i =>
      ⟨fun e => hx ⟨i.succ,by rw [Fin.cons_succ,e]⟩,fun e => hy ⟨i,e⟩⟩⟩
  · rintro ⟨h,hf,ha⟩
    refine ⟨?_,fun ⟨i,e⟩ => (ha i).2 e,hf⟩
    rintro ⟨j,hj⟩
    cases j using Fin.cases with
    | zero => rw [Fin.cons_zero] at hj; exact h hj.symm
    | succ i => rw [Fin.cons_succ] at hj; exact (ha i).1 hj

open scoped Classical in
def contribution (z : Role p × Fin n → R) (u v : Fin n → Expr n p)
    (w : Fin p → Fin n → Expr n p) (x y : Fin n) (f : Fin p → Fin n) :=
  if Separate x y f then value z (u x) * value z (v y) * ∏ i, value z (w i (f i)) else 0

theorem inject_rows (z : Role p × Fin n → R) (u v : Fin n → Expr n p)
    (w : Fin p → Fin n → Expr n p) :
    value z (inject univ (p+2) (rows u v w)) =
      ∑ x, ∑ y, ∑ f : Fin p → Fin n, contribution z u v w x y f := by
  classical
  rw [value_inject,injSum,sum_tuples]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_tuples]
  refine sum_congr rfl fun y _ => sum_congr rfl fun f _ => ?_
  simp only [contribution,separate_iff,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
    masked,mem_univ,ite_true,rows,mul_assoc]

end DyadicRank.MomentTwin
