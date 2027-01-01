import MathProofs.DyadicRank.MomentSep
import MathProofs.DyadicRank.MomentJointFind
import MathProofs.DyadicRank.MomentRediscoverRows
import MathProofs.DyadicRank.MomentScoutScore

/-! On a symmetric input the graph of incidences of universal
vertices has only two augmented rows. The mixed diagonal found
by the existing writer costs at most the witnessing diagonal. -/
noncomputable section
namespace DyadicRank.MomentSep
open Finset
open MomentJoint (Universal)
open MomentTwin (Undirected augment canonical canonical_valid)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n p : ℕ} {N : Input n} {S : Finset (Fin n)}

def diagonal (S : Finset (Fin n)) (x : Fin n) := decide (x ∈ S)

theorem star_row (hu : Undirected N) (hh : ∀ x ∈ S, Universal N x) (x : Fin n) :
    (augment (star N S) (diagonal S) x).toFinset = if x ∈ S then univ else S := by
  ext y
  by_cases hx : x ∈ S
  · by_cases hy : y = x
    · subst y
      simp [augment,diagonal,hx]
    · simp [augment,diagonal,hx,mem_star,hh x hx y hy]
  · have he (hy : y ∈ S) : y ∈ N x :=
      (hu y x).mp (hh y hy x (fun e => hx (e.symm ▸ hy)))
    simp only [augment,diagonal,decide_eq_true_eq,ite_eq_right hx,List.mem_toFinset,mem_star]
    exact ⟨fun h => h.2.resolve_left hx,fun hy => ⟨he hy,Or.inr hy⟩⟩

theorem star_volume (hu : Undirected N) (hn : ∀ x, x ∉ N x)
    (hh : ∀ x ∈ S, Universal N x) :
    (MomentFusion.plan (star N S)).volume ≤ 4*(n+1) := by
  let A : Finset (Finset (Fin n)) := {univ,S}
  let B := augment (star N S) (diagonal S)
  have ha : A.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have hs := star_symm hu S
  have hr (x : Fin n) : (B x).toFinset ∈ A := by
    unfold B
    rw [star_row hu hh]
    split <;> simp [A]
  have hl := (MomentRediscover.left_count hr).trans ha
  have ht : (univ.image (canonical B).right).card ≤ 2 := by
    refine (MomentRediscover.right_count (G := B) (A := A) ?_).trans ha
    intro x
    rw [(hs.aug (diagonal S)).column]
    exact hr x
  rw [MomentFusion.volume]
  exact (hs.optimal (D := diagonal S) (star_loopless hn S) (canonical_valid B)).trans
    (Nat.mul_le_mul_right (n+1) (Nat.mul_le_mul hl ht))

theorem star_units (hu : Undirected N) (hn : ∀ x, x ∉ N x)
    (hh : ∀ x ∈ S, Universal N x) (o : Order (Fin n)) (M : ℕ) (w : Rows n p) :
    MomentFive.units o (star N S) M w ≤ n+1+Arena.entries N+4*(n+1) := by
  rw [MomentScout.units_eq]
  refine Nat.add_le_add (Nat.add_le_add_left (star_le N S) _) ?_
  unfold MomentScout.score MomentFive.previous
  exact (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (star_volume hu hn hh)))

end DyadicRank.MomentSep
