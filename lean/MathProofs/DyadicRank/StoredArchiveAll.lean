import MathProofs.DyadicRank.StoredArchiveCuts

/-! From a resident host to a permanent file containing every
sibling factorization at one prime. The bound covers both scratch
reuse and the final output writes. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open Lookup (Packed)
open Emit (Sent)

namespace Plan
variable (p : Plan)
def depth := Nat.clog 2 p.n
def jobs := cuts p.depth 0 p.n
def capacity (r : ℕ) := p.depth*reserve r p.n p.e
def stop (r : ℕ) := p.top+p.w*p.capacity r
def shape : Shape := ⟨p.n,p.e,0,0⟩
def charge (r : ℕ) :=
  225*p.w*Project.scale p.shape r*p.shape.logSize^3 + 2*p.w*p.capacity r

theorem count : p.jobs.length = 2*(p.n-1) := cuts_count (Nat.le_pow_clog (by decide) _)

theorem enough (r : ℕ) (N : Rows) (hv : volume N (List.range p.n) ≤ p.e) :
    space r N p.jobs ≤ p.capacity r := by
  rw [List.range_eq_range'] at hv
  exact (space_cuts N r p.depth 0 p.n).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hv _))

end Plan

def all (p : Plan) (q : ℕ) (b : Bank) := run p q p.depth p.jobs p.top b

structure Stored (p : Plan) (q r : ℕ) [Fact q.Prime] (N : Rows) (z : Sent) : Prop where
  ready : Ready p N z.bank
  tape : ∃ xs, Tape q p.n p.w N p.jobs xs ∧ z.count = xs.length ∧ Packed p.top p.w z.bank xs
  count : z.count ≤ p.capacity r

variable {p : Plan} {q r : ℕ} [Fact q.Prime] {N : Rows} {b : Bank}

theorem all_spec (f : Fits p q) (u : Ready p N b) (hr : 1 ≤ r)
    (hb : Siblings p.n (Raw.compact N) r) (he : p.stop r ≤ b.size) :
    let z := all p q b
    Window p.raw (p.stop r) b z.bank ∧ Stored p q r N z ∧ z.probes ≤ p.charge r := by
  have hp := generated_le q (Raw.compact_simple N (List.range p.n)) hb
  unfold generate at hp
  rw [List.range_eq_range'] at hp
  have ha := safe_cuts (n := p.n) (by omega) hp
  have hs := p.enough r N u.entries
  have hz := run_spec f u le_rfl ha ((Nat.add_le_add_left (Nat.mul_le_mul_left _ hs) _).trans he)
  have hc := hz.count.trans hs
  have hw := hz.window.widen le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _)
  refine ⟨hw,⟨u.keep hw,hz.tape,hc⟩,hz.cost.trans (Nat.add_le_add ?_ (Nat.mul_le_mul_left _ hs))⟩
  have ht := Pool.aggregate_le (s := p.shape) q p.w hr hb u.entries
  rw [Plan.jobs,price_cuts,← List.range_eq_range']
  exact ht

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive
