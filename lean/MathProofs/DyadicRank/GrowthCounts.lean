import MathProofs.DyadicRank.GrowthRates
import MathProofs.DyadicRank.ForwardRates

/-! Recover every growth statistic from the live cursor. This is
an identity for the analysis, with no scan of the input or blocks.
Even retaining the statistics needs at most one extra bit per field. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Growth
open Arena (Word)
open Cache.Slots.Deferred (cursorWidth)
open Route (Input)
variable {n p d c D : ℕ} {a : Meter}

def capacity (d : ℕ) := 2^cursorWidth d - 1

def counts (d : ℕ) : Meter :=
  let r := cursorWidth d
  let k := capacity d
  ⟨r,k-r,2*k-r,k+k/2⟩

theorem Exact.recover (h : Exact a c) (hl : d ≤ c) (hu : c ≤ 2*d) :
    c = capacity d ∧ a = counts d := by
  have hr : a.requests = cursorWidth d := h.requests hl hu
  have hp := h.power
  rw [hr] at hp
  have hc : c = capacity d := by unfold capacity; omega
  refine ⟨hc,?_⟩
  have hm : a.copies = c-a.requests := by have := h.moved; omega
  have hf : a.fills = 2*c-a.requests := by have := h.initialized; omega
  have hk := h.overlap
  change Meter.mk a.requests a.copies a.fills a.peak = counts d
  simp only [counts,hm,hf,hk,hc,hr]

theorem Exact.widths (v : Word D) (h : Exact a v.val) :
    a.requests < 2^D ∧ a.copies < 2^D ∧ a.fills < 2^(D+1) ∧ a.peak < 2^(D+1) := by
  have hm := h.moved
  have hf := h.initialized
  have hk := h.overlap
  have hv := v.isLt
  rw [pow_succ]
  omega

theorem surcharge_eq (N : Input n) (p : ℕ) :
    surcharge N p = fee n (length N p) (counts (length N p)) := by
  obtain ⟨hu,hl,hc,he,_,_⟩ := totals N p
  simp only [surcharge,hu,(he.recover hl hc).2]

theorem balance (N : Input n) (p : ℕ) :
    let d := length N p
    let g := cursorWidth n
    surcharge N p + (7*g+1)*cursorWidth d = (2*g+1)*d + (14*g+5)*capacity d := by
  obtain ⟨hu,hl,hc,he,hr,_⟩ := totals N p
  have hb := fee_balance n (length N p) _ _ he
  rw [hr,(he.recover hl hc).1] at hb
  simpa only [surcharge,hu] using hb

/-- Compare against the old logical staged fee. The sign depends
on how often a new key survives the stamps. -/
theorem staged_comparison (N : Input n) (hp : 0 < p) (R : ℕ) :
    Forward.price N p + surcharge N p ≤ Neighbor.price N p R ↔
      fee n (Linked.arcs N) (counts (Linked.arcs N)) ≤ Forward.spoolFee n R (rawCount N) := by
  rw [Forward.price_gap N hp R,surcharge_eq,length,ite_eq_right hp.ne']
  omega

end DyadicRank.Sieve.Pinned.Discovery.Growth
