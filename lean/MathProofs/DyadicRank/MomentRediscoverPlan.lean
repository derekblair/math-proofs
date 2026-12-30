import MathProofs.DyadicRank.MomentFusionRank

/-! Rediscover both dictionaries on the survivors. An open diagonal
keeps the row and column counts meaningful even for asymmetric masks. -/
noncomputable section
namespace DyadicRank.MomentRediscover
open Batch (bits)
open MomentTwin (canonical)
open MomentLocal (reduced)
open MomentChoice (jobs)
open MomentFusion (score labels)
open Sieve.Pinned (Rows)
open Route (Input)
variable {n p : ℕ}

def panel (G : Input n) := (MomentTwin.discover G).1.plan G

theorem sound (G : Input n) : (panel G).Sound G :=
  MomentTwin.Maps.sound (N := G) (D := fun _ => false) (MomentTwin.canonical_valid G)

theorem volume (G : Input n) : (panel G).volume = (canonical G).volume :=
  (MomentTwin.discover G).1.volume_eq G

def prefer (N G : Input n) (v : ℕ) :=
  decide ((MomentTwin.discover G).1.volume ≤ min (labels N).1.volume v)

theorem prefer_iff (o : Order (Fin n)) (N G : Input n) (p : ℕ) :
    prefer N G (score o G p) = true ↔
      (panel G).volume ≤ min (MomentFusion.plan N).volume (jobs o G p) := by
  rw [prefer,decide_eq_true_eq,volume,MomentFusion.volume,MomentFusion.score_eq]
  rfl

def units (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  let G := reduced N M w
  n+1+Arena.entries N + min (panel G).volume (min (MomentFusion.plan N).volume (jobs o G p))

theorem units_le (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    units o N M w ≤ MomentFusion.count o N M w :=
  Nat.add_le_add_left (min_le_right _ _) _

theorem base (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    n+1 ≤ units o N M w ∧ Arena.entries N ≤ units o N M w := by
  exact ⟨(Nat.le_add_right _ (Arena.entries N)).trans (Nat.le_add_right _ _),
    (Nat.le_add_left _ (n+1)).trans (Nat.le_add_right _ _)⟩

end DyadicRank.MomentRediscover
