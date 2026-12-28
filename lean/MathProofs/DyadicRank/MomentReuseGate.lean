import MathProofs.DyadicRank.MomentReuseServe
import MathProofs.DyadicRank.MomentWireRun

/-! Probe only the largest prefix. A refusal returns before reading
the initial bank, sweeping a modulus or changing a single cell. -/
noncomputable section
namespace DyadicRank.MomentReuse
open Cache.Slots.Deferred.Direct (outputBits)
open MomentWire (Cells Result probe probe_eq port prepare cap length need)
open Sieve.Pinned (Rows)
open Route (Input)
variable {n p : ℕ}

def capacity (o : Order (Fin n)) (N : Input n) (M p : ℕ) :=
  max (need o N M p) (port n M p)

def saved (o : Order (Fin n)) (N : Input n) (M p : ℕ) :=
  3*min (need o N M p) (port n M p)+1

def run (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) :
    Option (Result (outputBits n M p+1)) × ℕ :=
  let z := probe (capacity o N M p) s
  let c := prepare o N M p + z.2
  if z.1 then
    let y := serve (cap o N p) (length o N p) M (MomentKey.program o N p).expr w s
    (some y,c+y.cost)
  else (none,c)

theorem run_iff (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) :
    (run o N M w s).1 ≠ none ↔ capacity o N M p ≤ s.length := by
  by_cases h : capacity o N M p ≤ s.length <;>
    simp [run,(probe_eq (capacity o N M p) s).1,h]

theorem refused (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells)
    (h : s.length < capacity o N M p) :
    run o N M w s = (none,prepare o N M p + (3*s.length+1)) := by
  obtain ⟨ht,hc⟩ := probe_eq (capacity o N M p) s
  simp [run,ht,hc,not_le.mpr h,min_eq_right h.le]

theorem probe_saving (o : Order (Fin n)) (N : Input n) (M p : ℕ) (s : Cells)
    (h : capacity o N M p ≤ s.length) :
    (probe (capacity o N M p) s).2 + saved o N M p =
      3*need o N M p + 3*port n M p + 2 := by
  rw [(probe_eq _ _).2,min_eq_left h]
  unfold capacity saved
  omega

end DyadicRank.MomentReuse
