import MathProofs.DyadicRank.MomentSepCostRows

/-! A second estimate avoids paying a quadratic degree for each
hub. Use the rectangle candidate when the whole chosen side
has few distinct rows after the hubs have been removed. -/
noncomputable section
namespace DyadicRank.MomentSep
open Finset
open MomentJoint (Universal)
open MomentTwin (Undirected augment canonical canonical_valid)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n p k : ℕ} {N : Input n} {S : Finset (Fin n)} {f : Fin n → Bool} {b : Bool}

def active (S : Finset (Fin n)) (f : Fin n → Bool) (b : Bool) :=
  univ.filter fun x => x ∉ S ∧ f x = b

theorem side_rows (hu : Undirected N) (hh : ∀ x ∈ S, Universal N x) (hc : Closed N S f)
    (b : Bool) (x : Fin n) :
    (augment (side N S f b) (diagonal S) x).toFinset ∈
      insert ∅ (insert (covered S f b)
        ((MomentTrace.rows (erase N S) (active S f b) univ).image fun R => S ∪ R)) := by
  by_cases hx : x ∈ S
  · rw [hub_row hh hx]
    exact mem_insert_of_mem (mem_insert_self _ _)
  by_cases hf : f x = b
  · rw [ordinary_row hu hh hc hx hf]
    refine mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem (fun R => S ∪ R) ?_))
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx,hf⟩,by rw [inter_univ]⟩
  · have he : (augment (side N S f b) (diagonal S) x).toFinset = ∅ := by
      ext y
      simp [augment,diagonal,hx,hf,mem_side]
    rw [he]
    exact mem_insert_self _ _

theorem side_volume (hu : Undirected N) (hn : ∀ x, x ∉ N x)
    (hh : ∀ x ∈ S, Universal N x) (hc : Closed N S f)
    (hr : (MomentTrace.rows (erase N S) (active S f b) univ).card ≤ k) :
    (MomentFusion.plan (side N S f b)).volume ≤ (k+2)^2*(n+1) := by
  let A := insert ∅ (insert (covered S f b)
    ((MomentTrace.rows (erase N S) (active S f b) univ).image fun R => S ∪ R))
  let B := augment (side N S f b) (diagonal S)
  have ha : A.card ≤ k+2 := (card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans hr))))
  have hs := side_symm hu S f b
  have he (x : Fin n) : (B x).toFinset ∈ A := side_rows hu hh hc b x
  have hl := (MomentRediscover.left_count he).trans ha
  have ht : (univ.image (canonical B).right).card ≤ k+2 := by
    refine (MomentRediscover.right_count (G := B) (A := A) ?_).trans ha
    intro x
    rw [(hs.aug (diagonal S)).column]
    exact he x
  rw [MomentFusion.volume,sq]
  exact (hs.optimal (D := diagonal S) (side_loopless hn S f b) (canonical_valid B)).trans
    (Nat.mul_le_mul_right (n+1) (Nat.mul_le_mul hl ht))

theorem global_units (hu : Undirected N) (hn : ∀ x, x ∉ N x)
    (hh : ∀ x ∈ S, Universal N x) (hc : Closed N S f)
    (hr : (MomentTrace.rows (erase N S) (active S f b) univ).card ≤ k)
    (o : Order (Fin n)) (M : ℕ) (w : Rows n p) :
    MomentFive.units o (side N S f b) M w ≤ n+1+Arena.entries N+(k+2)^2*(n+1) := by
  rw [MomentScout.units_eq]
  refine Nat.add_le_add (Nat.add_le_add_left (side_le N S f b) _) ?_
  unfold MomentScout.score MomentFive.previous
  exact (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (side_volume hu hn hh hc hr)))

end DyadicRank.MomentSep
