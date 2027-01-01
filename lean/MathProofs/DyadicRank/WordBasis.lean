import MathProofs.DyadicRank.WordRank
import MathProofs.DyadicRank.MergeTree

/-! Conversion from integer Gram entries and all candidate-prime
eliminations. The prime list is shared. The measured work covers
word reductions, pivot tests and elimination arithmetic. -/
noncomputable section
namespace DyadicRank.Bits
open Finset Matrix
variable {I : Type} [Fintype I] [DecidableEq I]

def trial (b k p : ℕ) (A : Matrix I I ℤ) : Finset I × ℕ :=
  let a := fun x y => reduce b p k (A x y)
  let s := select b p (Matrix.of fun x y => (a x y).1)
  (s.1, (∑ x, ∑ y, (a x y).2) + s.2)

def trialCost (b k d : ℕ) :=
  d * (d * (4*(b+1)*k)) + d * (b*d + pivotCost b d d)

theorem trial_spec (b k p : ℕ) (hp : p.Prime) (hb : p ≤ 2^b)
    (A : Matrix I I ℤ) (ha : ∀ x y, (A x y).natAbs < 2^k) :
    (trial b k p A).1 = Pivot.tryPrime A p ∧
    (trial b k p A).2 ≤ trialCost b k (Fintype.card I) := by
  let inst : Fact p.Prime := ⟨hp⟩
  have hs := select_spec b hb (Pivot.over (ZMod p) A)
  have e : (Matrix.of fun x y => (reduce b p k (A x y)).1) =
      words (Pivot.over (ZMod p) A) := by
    ext x y
    rw [of_apply, reduce_spec _ hb _ _ (ha x y)]
    rfl
  have hc (x y : I) : (reduce b p k (A x y)).2 = 4*(b+1)*k := by
    rw [reduce_spec _ hb _ _ (ha x y)]
  simp only [trial, e, hc, sum_const, card_univ, smul_eq_mul, Pivot.tryPrime, dite_eq_left hp]
  exact ⟨hs.1, Nat.add_le_add_left hs.2.2 _⟩

def trials (b k : ℕ) (A : Matrix I I ℤ) : List ℕ → Finset I × ℕ
  | [] => (∅, 0)
  | p :: ps =>
    let a := trial b k p A
    let c := trials b k A ps
    (if c.1.card ≤ a.1.card then a.1 else c.1, a.2+c.2)

theorem trials_spec (b k : ℕ) (A : Matrix I I ℤ) (ha : ∀ x y, (A x y).natAbs < 2^k)
    (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime ∧ p ≤ 2^b) :
    (trials b k A ps).1 = Pivot.best A ps ∧
    (trials b k A ps).2 ≤ ps.length * trialCost b k (Fintype.card I) := by
  induction ps with
  | nil => simp [trials, Pivot.best]
  | cons p ps ih =>
    obtain ⟨he,hc⟩ := ih (fun q h => hp q (List.mem_cons_of_mem _ h))
    obtain ⟨hq,hb⟩ := hp p List.mem_cons_self
    obtain ⟨hx,hy⟩ := trial_spec _ _ _ hq hb A ha
    simp only [trials, Pivot.best, hx, he, List.length_cons, Nat.succ_mul, add_comm
      (ps.length * trialCost b k (Fintype.card I))]
    exact ⟨trivial, Nat.add_le_add hy hc⟩

def perCube (b k : ℕ) := 4*(b+1)*k + b + (2*b+1)*productCost b + cellCost b

theorem cubic (b k d : ℕ) : trialCost b k d ≤ d^3 * perCube b k := by
  have h : d ≤ d^2 := by nlinarith
  have h' : d^2 ≤ d^3 := by simpa [pow_succ, pow_two, mul_assoc] using Nat.mul_le_mul_left d h
  unfold trialCost pivotCost perCube
  have he := Nat.mul_le_mul_right (4*(b+1)*k+b) h'
  have hf := Nat.mul_le_mul_right ((2*b+1)*productCost b) (h.trans h')
  linarith

open Sparse

def wordWidth (n W : ℕ) := Nat.clog 2 (searchLimit ((n+1) * logs n W))

theorem prime_fits (n W d p : ℕ) (hd : d ≤ n) (hp : p ∈ moduli 1 (Gram.cap d W)) :
    p ≤ 2^(wordWidth n W) := by
  have he : Nat.clog 2 (2*Gram.cap d W+1) + Nat.clog 2 1 ≤ (n+1)*logs n W := by
    rw [show Nat.clog 2 1 = 0 by simp, add_zero, ← (moduli_spec 1 _ Nat.one_pos).1]
    by_cases hz : d = 0
    · subst d
      have hm : (moduli 1 (Gram.cap 0 W)).length = 2 := by
        rw [(moduli_spec 1 _ Nat.one_pos).1]
        simp only [Gram.cap, Nat.factorial_zero, pow_zero, mul_one]
        decide
      rw [hm]
      exact (show 2 ≤ logs n W by unfold logs; omega).trans (Nat.le_mul_of_pos_left _ (by omega))
    · exact (rounds_le hd (Nat.pos_of_ne_zero hz)).trans
        (Nat.mul_le_mul_right _ (by omega))
  refine (prime_bound 1 (Nat.clog 2 (2*Gram.cap d W+1)) p hp).trans
    (le_trans ?_ (Nat.le_pow_clog (by decide) _))
  unfold searchLimit
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ he))
    (Nat.succ_le_succ (Nat.clog_mono_right 2 (Nat.succ_le_succ he)))

variable {J : Type} [Fintype J] [DecidableEq J]

def gramTrials (R : I → Finset J) (s : Finset I) :=
  trials (wordWidth (Fintype.card I) (limit J)) (Nat.clog 2 (limit J+1)) (gram R s)
    (moduli 1 (Gram.cap s.card (limit J)))

def gramRate (n W : ℕ) := perCube (wordWidth n W) (Nat.clog 2 (W+1))

theorem gramTrials_spec (R : I → Finset J) (s : Finset I) :
    (gramTrials R s).1.image Subtype.val = keep R s ∧
    (gramTrials R s).2 ≤ rounds s.card (limit J) * s.card^3 * gramRate (Fintype.card I) (limit J) := by
  have ha (i j : s) : (gram R s i j).natAbs < 2 ^ Nat.clog 2 (limit J+1) := by
    have h := gram_bound R s i j
    rw [Int.abs_eq_natAbs] at h
    exact (Nat.lt_succ_of_le (Int.ofNat_le.mp h)).trans_le (Nat.le_pow_clog (by decide) _)
  have hm := (moduli_spec 1 (Gram.cap s.card (limit J)) Nat.one_pos).2.2.1
  have he := trials_spec _ _ (gram R s) ha _ (fun p hp =>
    And.intro (hm p hp).1 (prime_fits _ _ _ p (card_le_univ s) hp))
  rw [Fintype.card_coe] at he
  unfold gramTrials keep Pivot.modularRows
  rw [Fintype.card_coe]
  refine ⟨congrArg (fun z : Finset s => z.image Subtype.val) he.1, ?_⟩
  rw [mul_assoc]
  exact he.2.trans (Nat.mul_le_mul_left _ (cubic _ _ _))

end DyadicRank.Bits
