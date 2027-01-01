import MathProofs.DyadicRank.MomentEmitDraft
import MathProofs.DyadicRank.MomentShoreBits

/-! Logical syntax records. The payload reserves a three-bit tag,
a coordinate, two child links and an instruction count. Allow a write
and two reads at construction, then one read per prime. The model
leaves allocation, length extraction and recursion control separate. -/
noncomputable section
namespace DyadicRank.MomentEmit
open Batch (bits)
open Cache (readInts)
open Cache.Slots (transfer)
open Sieve Sieve.Pinned
open MomentShore (rowsPrice count_digits)
variable {n p g : ℕ}

def record (h d p : ℕ) := 3 + bits (2+p) + h + 3*d
def traffic (h d t p : ℕ) := (3+t)*transfer d (record h d p)

def fee (M : ℕ) (a : Draft (Role p × Fin n)) :=
  a.columns + a.cells*traffic (bits n) (bits a.length) (Radix.requests (WordSieve.bound n M p)) p

def rate (h d u p : ℕ) := d + traffic h d (MomentWidth.trials h u p) p

def rows (n g h u p : ℕ) :=
  (n+1)*g*rate h (h+1+bits g) u p + rowsPrice n g h u p

theorem fee_bound (M : ℕ) {a : Draft (Role p × Fin n)} {f : MomentSingle.Expr n p}
    (ha : Built a f) (hl : f.size ≤ (n+1)*g) :
    fee M a ≤ (n+1)*g*rate (bits n) (bits n+1+bits g) (bits M) p := by
  have hd := count_digits hl
  have ht := MomentTail.trial_bound n M p
  rw [fee,ha.length,rate,Nat.mul_add]
  refine Nat.add_le_add (ha.columns.trans (Nat.mul_le_mul hl hd))
    (Nat.mul_le_mul (ha.cells.trans hl) ?_)
  unfold traffic transfer record
  gcongr

def serve (M : ℕ) (a : Draft (Role p × Fin n)) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :=
  let y := MomentSingle.writeProgram a.length M a.expr w old
  (y.1,fee M a+y.2)

set_option maxHeartbeats 800000 in
theorem serve_bound (o : Order (Fin n)) (N : Route.Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p))
    {a : Draft (Role p × Fin n)} {f : MomentSingle.Expr n p}
    (ha : Built a f) (hv : MomentSingle.Agrees f N) (hs : Tape.Ram.SimpleFormula f)
    (hl : f.size ≤ (n+1)*g) :
    let y := serve M a w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ rows n g (bits n) (bits M) p := by
  obtain ⟨he,hy,hc⟩ := MomentSingle.program_bound o N hn _ M f hv hs le_rfl w hm hw old
    (count_digits hl)
  simp only [serve,ha.expr,ha.length]
  exact ⟨he,hy,Nat.add_le_add (fee_bound M ha hl) (hc.trans (MomentShore.absorb hl (bits M) p))⟩

end DyadicRank.MomentEmit
