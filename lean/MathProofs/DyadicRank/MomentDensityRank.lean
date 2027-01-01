import MathProofs.DyadicRank.MomentDensityBound
import MathProofs.DyadicRank.MomentPeelBound

/-! A bound on the sum of distinct incidences times a ticket
threshold can use either term of the rank allowance. The ranks
of the two proposed sides need not be comparable. -/
noncomputable section
namespace DyadicRank.MomentDensity
open Cache.Slots.Deferred.Direct (arcCount arcCount_le)
open MomentIsland (part)
open MomentLocal (quota reduced root)
open MomentPeel (Cover)
open MomentScout (score)
open MomentTrial (Colour)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M d r a c : ℕ} {N : Input n} {o : Order (Fin n)} {w : Rows n p} {f : Colour n}

theorem roof (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    score o N M w ≤ root o (reduced N M w) p := by
  have h := MomentShelter.units_root o N M w
  rw [MomentScout.units_eq] at h
  omega

theorem cover (M : ℕ) (w : Rows n p) (hc : Cover N (2+p) 6 (depth o) o.vertices a) :
    score o N M w ≤ a := by
  refine (roof o N M w).trans (MomentPeel.covered hc ?_)
  intro u q h
  have ht := MomentTransfer.letters_bound (MomentPrune.selected N M w) N u
  unfold reduced
  omega

theorem unfiltered (hc : Cover N (2+p) 2 (depth o) o.vertices a) (he : reduced N M w = N) :
    score o N M w ≤ a := by
  refine (roof o N M w).trans ?_
  rw [he]
  exact MomentPeel.covered hc (fun _ _ h => h)

theorem absorb (hr : 1 ≤ r) (hp : 3 ≤ p) (hd : 1 ≤ d) (hf : Eligible N d f)
    (ha : 6*d*arcCount N + score o (part N f true) M w ≤ c*quota n (Arena.entries N) r p) :
    units o N M w ≤ (2+c)*quota n (Arena.entries N) r p := by
  have he := Nat.le_mul_of_pos_right (Arena.entries N) hr
  have hv := Nat.le_mul_of_pos_right (n+1) (MomentGrid.scale_pos hr hp)
  have hb : 2*(n+1)+Arena.entries N ≤ 2*quota n (Arena.entries N) r p := by
    unfold quota
    omega
  refine (witness o M w hd hf).trans ?_
  rw [Nat.add_mul 2 c,Nat.add_assoc _ (6*d*arcCount N)]
  exact Nat.add_le_add hb ha

theorem ranked {b : ℕ} (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (hd : 1 ≤ d) (hf : Eligible N d f)
    (hc : d ≤ c*r) (ht : Cover (part N f true) (2+p) 6 (depth o) o.vertices a)
    (ha : a ≤ b*quota n (Arena.entries N) r p) (s : Cells) :
    Priced o N M w s ((2+(6*c+b))*quota n (Arena.entries N) r p) := by
  refine priced hn hm hw (by omega) (absorb hr hp hd hf ?_) s
  rw [Nat.add_mul (6*c) b]
  refine Nat.add_le_add ?_ ((cover M w ht).trans ha)
  calc
    _ ≤ 6*(c*r)*Arena.entries N := Nat.mul_le_mul (Nat.mul_le_mul_left _ hc) (arcCount_le N)
    _ = 6*c*(Arena.entries N*r) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

end DyadicRank.MomentDensity
