import MathProofs.DyadicRank.FastSchur
import MathProofs.DyadicRank.RankSetup
import MathProofs.DyadicRank.RankCertificate

/-! Test the Schur promise using the words of the recursive solves.
A failed pivot is a branch to the general algorithm. -/
namespace DyadicRank.SevenWords
open SevenProduct Matrix
variable {p b : ℕ} [Fact p.Prime]

def accepts (K : Kernel) (b p : ℕ) : (m : ℕ) → Sq ℕ (2^m) → Bool
  | 0, _ => true
  | m+1, W =>
    let X := W.submatrix (halves m) (halves m)
    let u := solve K b p m X.toBlocks₁₁
    accepts K b p m X.toBlocks₁₁ && !(Bits.zeroTest b u.1).1 &&
      accepts K b p m (complement K b p m u.2 X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂)

theorem accepts_iff (K : Kernel) (hk : Correct K p) (hp : p ≤ 2^b)
    (m : ℕ) (W : Sq (ZMod p) (2^m)) :
    accepts K b p m (words W) = true ↔ admissible m W := by
  induction m with
  | zero => simp [accepts,admissible]
  | succ m ih =>
    let X := W.submatrix (halves m) (halves m)
    let A := X.toBlocks₁₁
    let B := X.toBlocks₁₂
    let C := X.toBlocks₂₁
    let D := X.toBlocks₂₂
    let u := solve K b p m (words A)
    rw [accepts,Bool.and_eq_true,Bool.and_eq_true]
    change (accepts K b p m (words A) = true ∧ (! (Bits.zeroTest b u.1).1) = true) ∧
      accepts K b p m (complement K b p m u.2 (words B) (words C) (words D)) = true ↔
      A.det ≠ 0 ∧ admissible m A ∧ admissible m (D - C*A⁻¹*B)
    rw [ih]
    by_cases ha : admissible m A
    · obtain ⟨hd,hi⟩ := solve_ok K hk hp m A ha
      unfold u
      simp only [hd,Bits.zeroTest_spec b (A.det.val_lt.trans_le hp),ZMod.val_eq_zero,
        Bool.not_eq_true',decide_eq_false_iff_not]
      by_cases hn : A.det ≠ 0
      · rw [hi hn,complement_ok K hk hp,ih]
        simp [ha,hn]
      · simp [hn]
    · simp [ha]

/-- The fallback takes arbitrary canonical certificate words. Supplying
empty data is allowed and needs no certificate generation. -/
noncomputable def adaptive (b p m : ℕ) (W : Sq ℕ (2^m)) (s : Finset (Fin (2^m)))
    (L R U V : Sq ℕ (2^m)) :=
  let T := Rank48.generate b p
  let K := Rank48.kernel b p T
  if accepts K b p m W then analyzeWith K b p m W
  else RankCertificate.inspect b p T W s L R U V

theorem adaptive_ok (hp : p ≤ 2^b) (hn : (16:ZMod p) ≠ 0) (m : ℕ)
    (W : Sq (ZMod p) (2^m)) (s : Finset (Fin (2^m))) (L R U V : Sq (ZMod p) (2^m)) :
    adaptive b p m (words W) s (words L) (words R) (words U) (words V) =
      (W.det.val,W.rank,words W.adjugate) := by
  simp only [adaptive,Rank48.generate_eq hp hn]
  split
  next h =>
    exact Rank48.analyze48_ok hp hn m W
      ((accepts_iff _ (fun _ => Rank48.square_ok hp hn) hp m W).mp h)
  next => exact RankCertificate.inspect_ok hp hn W s L R U V

end DyadicRank.SevenWords

namespace DyadicRank.Rank48
open SevenWords

/-- Conservative charge for the guard. Allow a whole solve at each
node for the leading solve, complement and zero test, without sharing
with any other invocation. -/
def guardCost (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => 2*guardCost b m + elimination b (m+1)

theorem guardCost_le (b m : ℕ) :
    guardCost b m ≤ 5*(4*b+1716)*48^(m/2)*price b := by
  have even (j : ℕ) : guardCost b (2*j) ≤ 2*(4*b+1716)*48^j*price b := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have h := elimination_le b (2*j+1)
      have k := elimination_le b (2*j+1+1)
      rw [show (2*j+1)/2 = j by omega] at h
      rw [show (2*j+1+1)/2 = j+1 by omega,pow_succ] at k
      rw [show 2*(j+1) = 2*j+1+1 by omega,guardCost,guardCost,pow_succ]
      linarith [Nat.zero_le (b*48^j*price b),Nat.zero_le (48^j*price b)]
  have h := even (m/2)
  rcases show m = 2*(m/2) ∨ m = 2*(m/2)+1 by omega with he|he
  · conv => lhs; rw [he]
    exact h.trans (by gcongr; decide)
  · have k := elimination_le b m
    conv => lhs; rw [he,guardCost,← he]
    linarith

theorem guardedCost_le (b m : ℕ) :
    guardCost b m + analysisCost b m ≤ (28*b+12022)*48^(m/2)*price b := by
  linarith [guardCost_le b m,analysisCost_le b m]

end DyadicRank.Rank48
