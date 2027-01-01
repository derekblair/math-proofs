import MathProofs.DyadicRank.MomentSepHits

/-! Feed the ordered hits into the writer. Retain the logical
search allowance for setup and staging. The mark bank is separate
from the supplied answer tape and costs n bits even on refusal. -/
noncomputable section
namespace DyadicRank.MomentSep.Marks
open Batch (bits)
open MomentDuo (Spec)
open MomentTrial (base)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M z r : ℕ} {N : Input n} {o : Order (Fin n)} {w : Rows n p} {f : Flag n}

def run (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) :=
  let a := collect N
  let t := route o N M w a.1 s
  (t.1,t.2+base N*MomentJoint.searchRate (bits n) (bits M) p+a.2)

theorem run_eq (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) :
    let t := dispatch o N M w s
    run o N M w s = (t.1,t.2+fee n (Arena.entries N)) := by
  rw [run,collect_eq,dispatch]
  dsimp only
  rw [route_eq]

theorem input_le (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    base N ≤ (plan o N M w).units := by
  unfold plan
  split
  · exact le_max_left _ _
  · cases MomentJoint.findHub N with
    | none => exact Nat.le_add_right _ _
    | some u => exact MomentJoint.base_le o N u M w

def rate (h i u p : ℕ) := combined h i u p + perTarget h

def Priced (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) (z : ℕ) :=
  let v := plan o N M w
  Spec N M w s v.demand v.reach (z*rate (bits n) (bits (Arena.entries N)) (bits M) p)
    (run o N M w s)

theorem priced (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (hp : 3 ≤ p) (hz : (plan o N M w).units ≤ z) (s : Cells) :
    Priced o N M w s z := by
  obtain ⟨ha,ht,hc⟩ := dispatch_spec hn hm hw hp hz s
  have hb := (input_le o N M w).trans hz
  unfold Priced
  rw [run_eq,rate,Nat.mul_add z]
  refine ⟨ha,ht,?_⟩
  change (dispatch o N M w s).2 + fee n (Arena.entries N) + (plan o N M w).demand ≤ _
  rw [Nat.add_right_comm]
  exact Nat.add_le_add hc ((fee_le N).trans (Nat.mul_le_mul_right _ hb))

theorem previous (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (hp : 3 ≤ p) (s : Cells) :
    Priced o N M w s (MomentJoint.selected o N M w) :=
  priced hn hm hw hp (inherited o hn M w) s

theorem two_rows {v : Rows n 3} (hu : MomentTwin.Undirected N) (hn : ∀ x, x ∉ N x)
    (hm : 1 ≤ M) (hw : ∀ j, small M (v j)) (ht : MomentJoint.Two N) (h : Stair o N f r)
    (s : Cells) : Priced o N M v s (8*Arena.entries N) :=
  priced hn hm hw le_rfl (plan_stair hu hn ht h M v) s

end DyadicRank.MomentSep.Marks
