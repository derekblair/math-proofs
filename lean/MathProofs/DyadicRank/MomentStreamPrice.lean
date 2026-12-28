import MathProofs.DyadicRank.MomentStreamRoute

/-! One input-linear surcharge on both success and refusal. The
width depends on the recorded raw length, including repetitions. -/
noncomputable section
namespace DyadicRank.MomentStream
open Batch (bits)
open MomentDuo (Spec)
open MomentSep (plan dispatch combined)
open MomentTrial (base)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p M z r : ℕ} {N : Input n} {o : Order (Fin n)} {w : Rows n p} {a b : Bank}

def rate (A h : ℕ) :=
  fieldCost A h+(h+2)+(inputCost A h+touchCost A h)+(inputCost A h+2*h)+(h+2)

theorem cost_le (N : Input n) :
    cost n (Arena.entries N) (found N).length ≤
      base N * rate (width n (Arena.entries N)) (bits n) := by
  have hn : n ≤ base N := by unfold base; omega
  have he : Arena.entries N ≤ base N := Nat.le_add_left _ _
  have hj : (found N).length ≤ base N := by
    unfold found MomentSep.Marks.hits
    exact (List.length_filter_le _ _).trans ((List.length_finRange n).le.trans hn)
  let A := width n (Arena.entries N)
  let h := bits n
  calc
    _ ≤ startCost A h (base N) + bill A h (base N) (base N) (base N) := by
      unfold cost startCost bill
      dsimp only [A,h]
      gcongr
    _ = _ := by unfold startCost bill rate; ring

def total (n e M p : ℕ) :=
  combined (bits n) (bits e) (bits M) p + rate (width n e) (bits n)

def Priced (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells)
    (b a : Bank) (z : ℕ) :=
  let v := plan o N M w
  Spec N M w s v.demand v.reach (z*total n (Arena.entries N) M p)
    (run o N M w s (Arena.entries N) b a)

theorem priced (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 3 ≤ p)
    (hz : (plan o N M w).units ≤ z) (hr : Encoded N b) (hb : n*bits n ≤ a.size) (s : Cells) :
    Priced o N M w s b a z := by
  obtain ⟨ha,ht,hc⟩ := MomentSep.dispatch_spec hn hm hw hp hz s
  have hi := (MomentSep.Marks.input_le o N M w).trans hz
  unfold Priced
  rw [run_eq o M w s hr hb,total,Nat.mul_add z]
  refine ⟨ha,ht,?_⟩
  change (dispatch o N M w s).2 + cost n (Arena.entries N) (found N).length +
    (plan o N M w).demand ≤ _
  rw [Nat.add_right_comm]
  exact Nat.add_le_add hc ((cost_le N).trans (Nat.mul_le_mul_right _ hi))

theorem two_rows {v : Rows n 3} {f : MomentSep.Flag n} (hu : MomentTwin.Undirected N)
    (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M) (hw : ∀ j, small M (v j)) (ht : MomentJoint.Two N)
    (h : MomentSep.Stair o N f r) (hr : Encoded N b) (hb : n*bits n ≤ a.size) (s : Cells) :
    Priced o N M v s b a (8*Arena.entries N) :=
  priced hn hm hw le_rfl (MomentSep.plan_stair hu hn ht h M v) hr hb s

end DyadicRank.MomentStream
