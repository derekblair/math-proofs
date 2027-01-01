import MathProofs.DyadicRank.StoredOperandRow
import MathProofs.DyadicRank.StoredBuildVisitRounds
import MathProofs.DyadicRank.StoredPadQuota

/-! Exact scatter count and the full-list inspection reserve. The
bound covers a single independent program, including rank drops
and inherited terms retained at ancestors. -/
noncomputable section
namespace DyadicRank.StoredOperand
open StoredBuild (visits prepare visitRate visits_root)
open StoredPivot (strip strip_spec)
open StoredPad (hostList)
open MomentLocal (quota)
open Route (Input)
variable {n q p r : ℕ} [Fact q.Prime] {N : Input n}

def writes (q : ℕ) [Fact q.Prime] (N : Input n) : ℕ → List (Fin n) → ℕ
  | 0, _ => 0
  | d+1, vs =>
    let s := (left vs).toFinset
    let t := (right vs).toFinset
    let i := (strip (ZMod q) N s t).length
    let j := (strip (ZMod q) N t s).length
    writes q N d (left vs) + writes q N d (right vs) + vs.length*(i+j)

theorem writes_le (d : ℕ) (vs : List (Fin n)) (ha : bounded (Sparse.host N) r d vs) :
    writes q N d vs ≤ 2*d*vs.length*r := by
  induction d generalizing vs with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    obtain ⟨hi,hj,hl,hr⟩ := Sparse.split_bounds ha
    have ht := Nat.mul_le_mul_left vs.length (Nat.add_le_add
      ((strip_spec (q := q) N _ _).1.trans hi) ((strip_spec (q := q) N _ _).1.trans hj))
    rw [writes]
    refine (Nat.add_le_add (Nat.add_le_add (ih _ hl) (ih _ hr)) ht).trans_eq ?_
    rw [show vs.length = (left vs).length + (right vs).length by rw [← List.length_append,join]]
    ring

def budget (A H b q p : ℕ) [Fact q.Prime] (o : Order (Fin n)) (N : Input n) :=
  writes q N (depth o) o.vertices * cell n b +
    visits q N (prepare N).1 p (depth o) o.vertices 0 * (unit A H n b)

def factor (A H n b d p : ℕ) := 4*d*cell n b + visitRate d p*unit A H n b

theorem budget_le (A H b : ℕ) (o : Order (Fin n)) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices) :
    budget A H b q p o N ≤ quota n (Arena.entries N) r p * factor A H n b (depth o) p := by
  have hw := writes_le (q := q) _ _ ha
  rw [Arena.length_eq] at hw
  have hu : n*r ≤ 2*quota n (Arena.entries N) r p :=
    (Nat.mul_le_mul_right r (Nat.le_add_right n _)).trans (StoredFast.row_room n _ hr hp)
  have hx : writes q N (depth o) o.vertices ≤ 2*depth o*(2*quota n (Arena.entries N) r p) :=
    hw.trans ((Nat.mul_assoc (2*depth o) n r).le.trans (Nat.mul_le_mul_left _ hu))
  refine (Nat.add_le_add (Nat.mul_le_mul_right (cell n b) hx)
    (Nat.mul_le_mul_right (unit A H n b) (visits_root (q := q) o N hr hp ha))).trans_eq ?_
  unfold factor
  ring

theorem doubled (A H b : ℕ) (o : Order (Fin n)) (a : Fin n) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices) :
    budget A H b q p (StoredPad.order o) (hostList N a) ≤
      4*quota n (Arena.entries N) r p * factor A H (n+n) b (depth o+1) p := by
  refine (budget_le (q := q) A H b (StoredPad.order o) hr hp (StoredPad.rank_bound o a hr ha)).trans ?_
  rw [StoredPad.depth_order o (Nat.zero_lt_of_lt a.isLt)]
  exact Nat.mul_le_mul_right _ (StoredPad.quota_le N a hr hp)

end DyadicRank.StoredOperand
