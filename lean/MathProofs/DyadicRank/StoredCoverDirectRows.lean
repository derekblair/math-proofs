import MathProofs.DyadicRank.StoredQuotProgram

/-! On a list containing both endpoint classes, mask the first
two rows by the class maps. The remaining rows use the original
middle inputs. All roles take part in one collision recursion. -/
namespace DyadicRank.StoredCover
open Tape.Formula Tape.Ram
open MomentTwin (Maps)
open StoredQuot (Expr inputs)
open Sieve.Pinned (coefficient)
open Sieve.Pinned.Discovery (injectList injectList_spec)
variable {n : ℕ}

def endpoint (p : ℕ) (b : Bool) (f : Fin n → Fin n) (i x : Fin n) : Expr n p :=
  if f x = i then .leaf (.inl (.inl b,x)) else .lit 0

def directRows (C : Maps n) (p : ℕ) (i j : Fin n) : Fin (p+2) → Fin n → Expr n p :=
  Fin.cons (endpoint p false C.left i) (Fin.cons (endpoint p true C.right j) (inputs n p))

def direct (C : Maps n) (p : ℕ) (i j : Fin n) (l : List (Fin n)) : Expr n p :=
  injectList l (p+2) (directRows C p i j)

theorem direct_row_spec (C : Maps n) (p : ℕ) (i j : Fin n) (k : Fin (p+2)) (a : Fin n) :
    SimpleFormula (directRows C p i j k a) ∧ (directRows C p i j k a).size ≤ 2 := by
  cases k using Fin.cases with
  | zero =>
    simp only [directRows,Fin.cons_zero,endpoint]
    split <;> simp [SimpleFormula,Simple,size]
  | succ k =>
    cases k using Fin.cases with
    | zero =>
      simp only [directRows,Fin.cons_succ,Fin.cons_zero,endpoint]
      split <;> simp [SimpleFormula,Simple,size]
    | succ k =>
      simp only [directRows,Fin.cons_succ]
      exact ⟨True.intro,le_rfl⟩

theorem direct_spec (C : Maps n) (p : ℕ) (i j : Fin n) (l : List (Fin n)) (hd : l.Nodup) :
    SimpleFormula (direct C p i j l) ∧
      (direct C p i j l).size+1 ≤ (l.length+1)*coefficient (p+2) := by
  have h := injectList_spec l l.toFinset hd rfl (p+2) (directRows C p i j)
  have hs := size_inject l.toFinset (p+2) 2 (directRows C p i j)
    (fun k a => (direct_row_spec C p i j k a).2)
  rw [List.toFinset_card_of_nodup hd] at hs
  refine ⟨h.literals (simple_inject _ _ _ (fun k a => (direct_row_spec C p i j k a).1)),?_⟩
  rw [direct,h.length,coefficient,Nat.mul_add]
  omega

end DyadicRank.StoredCover
