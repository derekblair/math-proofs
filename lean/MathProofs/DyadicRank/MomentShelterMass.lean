import MathProofs.DyadicRank.MomentShelterCuts

/-! Propagate the surviving alphabet through all arities. A blank
incurs no multiplicative loss under the three pruning masks. -/
noncomputable section
namespace DyadicRank.MomentShelter
open MomentLocal (letters mass degree_pred reduced root)
open MomentTrace (degree onCuts)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n q d b p : ℕ} {N G : Input n} {vs : List (Fin n)}

theorem mass_le (h : Active N q d vs)
    (hb : ∀ u, letters N u ≤ 2*q+1 → letters G u ≤ b+1) (a : ℕ) :
    mass G d vs a ≤ 2^d * (b+1)^degree a := by
  induction d generalizing vs a with
  | zero =>
    rw [mass]
    change 0 < _
    positivity
  | succ d ih =>
    have hl := hb vs (letters_le h)
    rw [Active,onCuts] at h
    have hs (j : ℕ) : mass G d (left vs) j + mass G d (right vs) j ≤
        2^(d+1)*(b+1)^degree j :=
      (Nat.add_le_add (ih (a := j) h.2.2.1) (ih (a := j) h.2.2.2)).trans_eq
        (by rw [pow_succ 2 d]; ring)
    rw [mass]
    refine max_le (hs a) ((Nat.mul_le_mul (Nat.pow_le_pow_left hl _) (hs (a-1))).trans_eq ?_)
    rw [← degree_pred a,pow_add (b+1)]
    ring

def factor (q p : ℕ) := (6*q+1)^degree (2+p)

theorem root_active (o : Order (Fin n)) (M : ℕ) (w : Rows n p)
    (h : Active N q (depth o) o.vertices) :
    root o (reduced N M w) p ≤ 2^depth o * factor q p := by
  refine mass_le (G := reduced N M w) (b := 6*q) h ?_ (2+p)
  intro u hu
  have ht := MomentTransfer.letters_bound (MomentPrune.selected N M w) N u
  unfold reduced
  omega

theorem root_rank (o : Order (Fin n)) (M : ℕ) (w : Rows n p)
    (h : bounded (Sparse.host N) d (depth o) o.vertices) :
    root o (reduced N M w) p ≤ 2^depth o * factor (2^d-1) p :=
  root_active o M w (of_rank h)

theorem original (o : Order (Fin n)) (p : ℕ)
    (h : bounded (Sparse.host N) d (depth o) o.vertices) :
    root o N p ≤ 2^depth o * (2*(2^d-1)+1)^degree (2+p) :=
  mass_le (G := N) (b := 2*(2^d-1)) (of_rank h) (fun _ hu => hu) (2+p)

end DyadicRank.MomentShelter
