import MathProofs.DyadicRank.PrimeImage

/-! Bit-addressed transfers. The low bit goes at the starting address.
The second result counts one probe for each array access. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
open Arena (Word narrow narrow_ok)
open Radix.PrimeTape (concatWord splitWord)

abbrev Bank := Array (Word 1)

def fetch : (w : ℕ) → ℕ → Bank → Word w × ℕ
  | 0, _, _ => (narrow 0 0,0)
  | w+1, k, a =>
    let t := fetch w (k+1) a
    (concatWord t.1 (a[k]?.getD (narrow 1 0)),t.2+1)

def put : (w : ℕ) → ℕ → Word w → Bank → Bank × ℕ
  | 0, _, _, a => (a,0)
  | w+1, k, z, a =>
    let p := splitWord w 1 z
    let t := put w (k+1) p.1 (a.setIfInBounds k p.2)
    (t.1,t.2+1)

def load (w k : ℕ) (a : Bank) := (fetch w k a).1
def store {w : ℕ} (k : ℕ) (z : Word w) (a : Bank) := (put w k z a).1

theorem fetch_probes (w k : ℕ) (a : Bank) : (fetch w k a).2 = w := by
  induction w generalizing k with
  | zero => rfl
  | succ w ih => simp only [fetch,ih]

theorem put_probes (w k : ℕ) (z : Word w) (a : Bank) : (put w k z a).2 = w := by
  induction w generalizing k a with
  | zero => rfl
  | succ w ih => simp only [put,ih]

theorem concat_split (w : ℕ) (z : Word (w+1)) :
    concatWord (splitWord w 1 z).1 (splitWord w 1 z).2 = z := by
  have hi : z.val / 2^1 < 2^w := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add]
    exact z.isLt
  have lo : z.val % 2^1 < 2^1 := Nat.mod_lt _ (by positivity)
  apply Fin.ext
  change (narrow (w+1) ((narrow 1 (z.val % 2^1)).val +
    2^1 * (narrow w (z.val / 2^1)).val)).val = z.val
  rw [narrow_ok _ _ lo,narrow_ok _ _ hi,Nat.mod_add_div,narrow_ok _ _ z.isLt]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
