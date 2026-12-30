import MathProofs.DyadicRank.StoredCoverDirectRows

/-! If both endpoint classes lie in the common middle set, the
restricted list and the full masked plan have identical weights
at every role and vertex. The argument works over any coefficient ring. -/
namespace DyadicRank.StoredCover
open Finset Tape.Formula
open MomentTwin (Maps Plan)
open StoredQuot (inputs extend)
open StoredJet (Site)
open Sieve.Pinned.Discovery (injectList_spec)
variable {n p : ℕ} {R : Type} [CommRing R]

theorem direct_value (P : Plan n) (C : Maps n) (v : Site n p → R) (i j : Fin n)
    {l : List (Fin n)} {s : Finset (Fin n)}
    (hd : l.Nodup) (he : l.toFinset = s) (hl : P.left = C.left) (hr : P.right = C.right)
    (hx : ∀ x, C.left x = i → x ∈ s) (hy : ∀ y, C.right y = j → y ∈ s)
    (ha : ∀ a, a ∈ s ↔ P.arc i a = true ∧ P.arc a j = true) :
    value (extend C v) (direct C p i j l) = value v (P.part p (i,j)) := by
  rw [direct,(injectList_spec l s hd he (p+2) (directRows C p i j)).eval (extend C v),
    Plan.part,value_inject,value_inject]
  apply congrArg (injSum : (Fin (p+2) → Fin n → R) → R)
  funext k a
  cases k using Fin.cases with
  | zero =>
    by_cases h : C.left a = i
    · simp [masked,directRows,MomentTwin.rows,endpoint,Plan.first,hl,h,hx a h,value,extend]
    · simp [masked,directRows,MomentTwin.rows,endpoint,Plan.first,hl,h,value]
  | succ k =>
    cases k using Fin.cases with
    | zero =>
      by_cases h : C.right a = j
      · simp [masked,directRows,MomentTwin.rows,endpoint,Plan.last,hr,h,hy a h,value,extend]
      · simp [masked,directRows,MomentTwin.rows,endpoint,Plan.last,hr,h,value]
    | succ k =>
      by_cases h : a ∈ s <;>
        simp only [masked,directRows,MomentTwin.rows,Fin.cons_succ,Plan.mid,Bool.and_eq_true,
          ← ha a,h,mem_univ,ite_true,ite_false,inputs,value,Int.cast_zero]
      rfl

end DyadicRank.StoredCover
