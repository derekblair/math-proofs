import MathProofs.DyadicRank.MomentShelterHalfPart
import MathProofs.DyadicRank.MomentDuoGate
import MathProofs.DyadicRank.MomentLocalBand

/-! The right call has no choices above its original subtree.
The padded left subtree pays one unit per padded leaf. -/
noncomputable section
namespace DyadicRank.MomentShelter
open MomentDuo (half)
open MomentIsland (Closed side side_left bounded_right bounded_blank bounded_part)
open MomentLocal (letters letters_pos mass mass_blank root reduced)
open MomentTrace (degree)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n p d : ℕ} {N : Input n}

theorem half_bound (o : Order (Fin n)) (p z : ℕ) (G : Input n)
    (hc : Closed N (side o)) (h : bounded (Sparse.host N) d (depth o - 1) (right o.vertices))
    (ht : ∀ u q, letters (half o N true) u ≤ 2*q+1 → letters G u ≤ z*q+1) :
    root o G p ≤ 2^(depth o-1) * (1+(z*(2^d-1)+1)^degree (2+p)) := by
  have hz : bounded (Sparse.host (half o N true)) 0 1 o.vertices :=
    bounded_right (d := 0) hc (side_left o) (by trivial)
  have he : letters G o.vertices = 1 := by
    refine le_antisymm ?_ (letters_pos G o.vertices)
    simpa using ht o.vertices 0 (letters_le (d := 0) (of_rank hz))
  have ha : bounded (Sparse.host (half o N true)) 0 (depth o - 1) (left o.vertices) := by
    apply bounded_blank
    intro x hx y
    simp [half,MomentIsland.mem_part,side_left o x hx]
  have hl : mass G (depth o-1) (left o.vertices) (2+p) ≤ 2^(depth o-1) := by
    simpa using mass_le (G := G) (b := z*0) (of_rank ha) (fun u => ht u 0) (2+p)
  have hr := mass_le (G := G) (b := z*(2^d-1)) (of_rank (bounded_part (side o) true h))
    (fun u => ht u (2^d-1)) (2+p)
  unfold root
  cases hd : depth o with
  | zero =>
    rw [mass]
    change 0 < _
    positivity
  | succ j =>
    rw [hd] at hl hr
    rw [mass_blank he,Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add hl hr

theorem half_original (o : Order (Fin n)) (p : ℕ) (hc : Closed N (side o))
    (h : bounded (Sparse.host N) d (depth o - 1) (right o.vertices)) :
    root o (half o N true) p ≤ 2^(depth o-1) * (1+(2*(2^d-1)+1)^degree (2+p)) :=
  half_bound o p 2 (half o N true) hc h (fun _ _ hu => hu)

theorem half_rank (o : Order (Fin n)) (M : ℕ) (w : Rows n p) (hc : Closed N (side o))
    (h : bounded (Sparse.host N) d (depth o - 1) (right o.vertices)) :
    root o (reduced (half o N true) M w) p ≤ 2^(depth o-1) * (1+factor (2^d-1) p) := by
  refine half_bound o p 6 (reduced (half o N true) M w) hc h ?_
  intro u q hu
  have ht := MomentTransfer.letters_bound (MomentPrune.selected (half o N true) M w)
    (half o N true) u
  unfold reduced
  omega

end DyadicRank.MomentShelter
