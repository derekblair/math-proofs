import Mathlib.Data.Nat.Choose.Bounds
import MathProofs.ATSPCore.Word
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Divide a permutation at its midpoint. Guess the set of letters on
the left and the automaton state at the seam. No memo table is needed. -/
noncomputable section
namespace ATSPCore.Word
open Finset
open scoped Classical
variable {V Q : Type} [Fintype Q] (w : Step V Q)

def solve : ℕ → Finset V → Q → Q → Option ℤ
  | 0, S, x, y => if S = ∅ then (if x = y then some 0 else none)
    else best S (fun u => w x u y)
  | k+1, S, x, y =>
    best (S.powersetCard (S.card/2)) fun A =>
      best univ fun z => combine (solve k A x z) (solve k (S \ A) z y)

lemma single (S : Finset V) (x y : Q) (b : ℤ) (hs : S.card ≤ 1) :
    Le (solve w 0 S x y) b ↔ Feasible w S x y b := by
  by_cases h : S = ∅
  · subst S
    have em (l : List V) : Order ∅ l ↔ l = [] := by
      constructor
      · intro ho
        exact List.length_eq_zero_iff.mp (order_length ho)
      · rintro rfl
        simp [Order]
    rw [solve, ite_eq_left rfl]
    constructor
    · rintro ⟨c,hc,hb⟩
      split at hc
      next he =>
        obtain rfl := Option.some.inj hc
        exact ⟨[],0,(em _).mpr rfl,⟨he,rfl⟩,hb⟩
      contradiction
    · rintro ⟨l,c,hl,hr,hb⟩
      obtain rfl := (em _).mp hl
      obtain ⟨he,rfl⟩ := hr
      exact ⟨0,ite_eq_left he,hb⟩
  obtain ⟨u,rfl⟩ := card_eq_one.mp (show S.card = 1 from
    le_antisymm hs (card_pos.mpr (nonempty_iff_ne_empty.mpr h)))
  have one (l : List V) : Order {u} l ↔ l = [u] := by
    constructor
    · intro ho
      obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (by simpa using order_length ho)
      rw [mem_singleton.mp ((ho.2 v).mp (by simp))]
    · rintro rfl
      simp [Order]
  rw [solve, ite_eq_right (singleton_nonempty u).ne_empty, le_best]
  simp only [mem_singleton,exists_eq_left]
  constructor
  · rintro ⟨c,hc,hb⟩
    exact ⟨[u],c,(one _).mpr rfl,⟨y,c,0,hc,⟨rfl,rfl⟩,(add_zero c).symm⟩,hb⟩
  · rintro ⟨l,c,hl,hr,hb⟩
    obtain rfl := (one _).mp hl
    obtain ⟨z,i,j,hi,ht,rfl⟩ := hr
    obtain ⟨rfl,rfl⟩ := ht
    exact ⟨i,hi,by simpa using hb⟩

theorem correct (k : ℕ) (S : Finset V) (x y : Q) (b : ℤ) (hs : S.card ≤ 2^k) :
    Le (solve w k S x y) b ↔ Feasible w S x y b := by
  induction k generalizing S x y b with
  | zero => exact single w S x y b (by simpa using hs)
  | succ k ih =>
    rw [pow_succ] at hs
    rw [solve,le_best,split w S x y b (S.card/2) (by omega)]
    apply exists_congr
    intro A
    apply and_congr_right
    intro hA
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hA
    have a : A.card ≤ 2^k := by omega
    have c : (S \ A).card ≤ 2^k := by rw [card_sdiff_of_subset sub]; omega
    simp only [le_best,mem_univ,true_and,le_combine,ih A _ _ _ a,ih (S \ A) _ _ _ c]

/-- Calls of the full recursion with B states, k remaining levels and q symbols. -/
def calls (B : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, q => 1 + q.choose (q/2) * B * (calls B k (q/2) + calls B k (q-q/2))

lemma half (q j : ℕ) (hj : 2*j ≤ q+1) :
    q.choose (q/2) * 4^j ≤ 2 * 4^q := by
  calc
    _ ≤ 2^q * 4^j := Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)
    _ = 2^(q+2*j) := by rw [pow_add,pow_mul,show (2:ℕ)^2=4 by decide]
    _ ≤ 2^(2*q+1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := by rw [pow_succ',pow_mul,show (2:ℕ)^2=4 by decide]

theorem calls_bound (B k q : ℕ) : calls B k q ≤ 4^q * (1+4*B)^k := by
  induction k generalizing q with
  | zero => simp only [calls,pow_zero,mul_one]; exact Nat.one_le_pow _ _ (by decide)
  | succ k ih =>
    have step (j : ℕ) (hj : 2*j ≤ q+1) :
        q.choose (q/2) * B * calls B k j ≤ 2 * 4^q * B * (1+4*B)^k := by
      calc
        _ ≤ q.choose (q/2) * B * (4^j * (1+4*B)^k) := Nat.mul_le_mul_left _ (ih j)
        _ = q.choose (q/2) * 4^j * B * (1+4*B)^k := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right B (half q j hj))
    rw [calls,mul_add,pow_succ _ k]
    have he : 1 ≤ 4^q * (1+4*B)^k := Nat.succ_le_of_lt (by positivity)
    linarith only [he,step (q/2) (by omega),step (q-q/2) (by omega)]

end ATSPCore.Word
