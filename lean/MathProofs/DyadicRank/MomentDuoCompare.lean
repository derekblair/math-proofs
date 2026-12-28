import MathProofs.DyadicRank.MomentDuoIssues
import MathProofs.DyadicRank.MomentIslandFilter
import MathProofs.DyadicRank.MomentShelterHalfPart

/-! Compare the five counts before minimizing. Padded calls need
a second row term, but raw entries are paid for only once in the
coefficient. The resulting statement applies to all directed inputs. -/
noncomputable section
namespace DyadicRank.MomentDuo
open MomentIsland (part side test Closed closed_reduced filtered mixed_part closed_aug)
open MomentFive (previous records)
open MomentLocal (reduced)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M : ℕ} {N : Input n} {f : Fin n → Bool} {o : Order (Fin n)} {w : Rows n p}

theorem previous_le (o : Order (Fin n)) (hc : Closed N f) (b : Bool) (M : ℕ) (w : Rows n p) :
    previous o (part N f b) (reduced (part N f b) M w) p ≤
      previous o N (reduced N M w) p := by
  rw [filtered hc,previous,previous,MomentRediscover.volume,MomentRediscover.volume,
    MomentFusion.volume,MomentFusion.volume,mixed_part hc b]
  unfold MomentChoice.jobs
  exact min_le_min (rectangle (closed_reduced hc M w) b)
    (min_le_min (rectangle (closed_aug hc _) b)
      (min_le_min (walks_le (reduced N M w) f b) (MomentShelter.root_part o (reduced N M w) f b p)))

theorem compare (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    units o N M w + Arena.entries N ≤ 2*MomentFive.units o N M w := by
  by_cases ht : test N (side o) = true
  · have hc := (MomentIsland.test_iff _ _).mp ht
    have ha (b : Bool) :
        min (records (half o N b)) (previous o (half o N b) (reduced (half o N b) M w) p) ≤
        min (records N) (previous o N (reduced N M w) p) :=
      min_le_min (records_le hc b) (previous_le o hc b M w)
    have he : Arena.entries (half o N false) + Arena.entries (half o N true) = Arena.entries N :=
      MomentIsland.entries N (side o)
    have hl := ha false
    have hr := ha true
    rw [units,ite_eq_left ht]
    unfold MomentFive.units
    omega
  · rw [units,ite_eq_right ht]
    have he := (MomentFive.base o N M w).2
    omega

theorem inherit_bound {z : ℕ} (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (hp : 0 < p) (hz : MomentFive.units o N M w ≤ z) (s : Cells) :
    Priced o N M w s (2*z) := by
  have ht := compare o N M w
  exact priced hn hm hw hp (by omega) s

end DyadicRank.MomentDuo
