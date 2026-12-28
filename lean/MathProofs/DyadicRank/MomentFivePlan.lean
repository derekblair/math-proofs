import MathProofs.DyadicRank.MomentTicketMeter
import MathProofs.DyadicRank.MomentDomainPort

/-! Use the original arcs and the existing mixed labels. Ties go
to the local formulas. No test needs a record list or a rank. -/
noncomputable section
namespace DyadicRank.MomentFive
open MomentFusion (plan labels score)
open MomentLocal (reduced)
open MomentRediscover (panel)
open MomentTicket (issues meter)
open MomentWire (port)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n p : ℕ}

def records (N : Input n) := issues (plan N) N

def previous (o : Order (Fin n)) (N G : Input n) (p : ℕ) :=
  min (panel G).volume (min (plan N).volume (MomentChoice.jobs o G p))

def prefer (N G : Input n) (v : ℕ) :=
  decide ((meter (plan N) N).val ≤ min (MomentTwin.discover G).1.volume (min (labels N).1.volume v))

theorem prefer_iff (o : Order (Fin n)) (N G : Input n) (p : ℕ) :
    prefer N G (score o G p) = true ↔ records N ≤ previous o N G p := by
  rw [prefer,decide_eq_true_eq,MomentTicket.meter_eq,MomentFusion.score_eq,
    records,previous,MomentRediscover.volume,MomentFusion.volume] <;> rfl

def choose (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  let G := reduced N M w
  prefer N G (score o G p)

def request (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  if choose o N M w then port n M p else MomentRediscover.request o N M w

def boundary (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  if choose o N M w then 0 else MomentRediscover.boundary o N M w

theorem interval (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    port n M p ≤ request o N M w ∧ request o N M w ≤ MomentRediscover.request o N M w := by
  have h := MomentRediscover.port_le o N M w
  rw [request]
  split
  · exact ⟨le_rfl,h⟩
  · exact ⟨h,le_rfl⟩

def units (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  n+1+Arena.entries N + min (records N) (previous o N (reduced N M w) p)

theorem base (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    n+1 ≤ units o N M w ∧ Arena.entries N ≤ units o N M w := by
  unfold units
  omega

theorem units_le (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    units o N M w ≤ MomentRediscover.units o N M w :=
  Nat.add_le_add_left (min_le_right _ _) _

theorem selected (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (h : choose o N M w = true) : records N ≤ units o N M w := by
  rw [units,min_eq_left ((prefer_iff o N (reduced N M w) p).mp h)]
  exact Nat.le_add_left _ _

theorem fallback (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (h : ¬ choose o N M w = true) : units o N M w = MomentRediscover.units o N M w := by
  have he := le_of_not_ge (mt (prefer_iff o N (reduced N M w) p).mpr h)
  rw [units,min_eq_right he] <;> rfl

end DyadicRank.MomentFive
