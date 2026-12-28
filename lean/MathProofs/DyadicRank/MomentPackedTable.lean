import MathProofs.DyadicRank.MomentPackedSum
import MathProofs.DyadicRank.MomentDensitySelect

/-! Retain tags while overwriting the obsolete heads and links
by the distinct outdegrees. The records then replace the sizes
and use the rest of the reserved space. -/
noncomputable section
namespace DyadicRank.MomentPacked
open Batch (bits)
open MomentDensity (degree batches arcs tickets)
open MomentTrial (width)
open Route (Input)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n k : ℕ} {a : Bank}

def atRecords (k n : ℕ) := heads k n+n*(2*bits n)
def limit (k n : ℕ) := atRecords k n+n*width n

theorem limit_eq (k n : ℕ) : limit k n = k+n*(6*bits n+2) := by
  unfold limit atRecords heads width MomentTicket.width
  ring

theorem fitsScan (k n : ℕ) : stop k n ≤ limit k n := by
  rw [limit_eq]
  unfold stop sizes links heads
  rw [Nat.mul_add n,Nat.mul_left_comm n 6]
  omega

theorem degree_lt (N : Input n) : (∑ x, degree N x) < 2^(2*bits n) :=
  (Batch.lt_two_pow _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
    (((Batch.bits_mono (MomentDensity.order_bound N)).trans (Batch.bits_mul n n)).trans_eq
      (two_mul _).symm))

structure Ready (k : ℕ) (N : Input n) (a : Bank) : Prop where
  names : (see k n a).tag = MomentLink.name N
  counts : ∀ i, (view (heads k n) n (2*bits n) a i).val = arcs N i
  issues : ∀ i, (view (atRecords k n) n (width n) a i).val = tickets N i

def prepare (k : ℕ) (N : Input n) (a : Bank) : Work :=
  let x := scan k N a
  let y := scatter k (heads k n) (2*bits n) (degree N) x.1
  let z := scatter k (atRecords k n) (width n) (batches N) y.1
  (z.1,x.2.1+y.2.1+z.2.1,x.2.2+y.2.2+z.2.2)

def probesTotal (N : Input n) := scanProbes N+n*(bits n+3*(2*bits n))+n*(bits n+3*width n)
def adders (N : Input n) := (MomentLink.store N).2.2+n*(2*bits n)+n*width n

set_option maxHeartbeats 1200000 in
theorem prepare_spec (N : Input n) (ha : limit k n ≤ a.size) :
    Window k (limit k n) a (prepare k N a).1 ∧ Ready k N (prepare k N a).1 ∧
    (prepare k N a).2 = (probesTotal N,adders N) := by
  have hh : k ≤ heads k n := Nat.le_add_right _ _
  have hr : heads k n ≤ atRecords k n := Nat.le_add_right _ _
  have hl : atRecords k n ≤ limit k n := Nat.le_add_right _ _
  obtain ⟨e,u,c⟩ := scan_spec N ((fitsScan k n).trans ha)
  obtain ⟨f,v,d⟩ := scatter_spec (degree N) (k := k) (l := heads k n) (w := 2*bits n) le_rfl
    ((hl.trans ha).trans_eq e.size.symm) (degree_lt N)
  have h := (name_keep f (le_refl (heads k n))).trans u
  have hb : (∑ x, batches N x) < 2^width n := by
    rw [MomentDensity.batches_eq]
    exact MomentDensity.records_lt N
  obtain ⟨g,t,q⟩ := scatter_spec (w := width n) (batches N) hr
    (ha.trans_eq (f.size.trans e.size).symm) hb
  rw [u] at v
  rw [h] at t
  have ht (i : Fin n) : MomentScatter.total (MomentLink.name N) (batches N) i = tickets N i := by
    rw [MomentDensity.batches_eq] <;> rfl
  refine ⟨(e.widen le_rfl (fitsScan k n)).trans
    ((f.widen hh hl).trans (g.widen (hh.trans hr) le_rfl)),
    ⟨(name_keep g hr).trans h,?_,?_⟩,?_⟩
  · intro i
    have hx := keep (k := heads k n) (n := n) (w := 2*bits n) g (Or.inl le_rfl)
    exact (congrArg (fun z => (z i).val) hx).trans (v i)
  · exact fun i => (t i).trans (ht i)
  · simp only [prepare,c,d,q,probesTotal,adders]

end DyadicRank.MomentPacked
