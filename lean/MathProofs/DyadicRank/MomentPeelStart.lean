import MathProofs.DyadicRank.MomentPeelScan
import MathProofs.DyadicRank.MomentPeelRoute

/-! Probe before any discovery or writes. An unsuccessful probe
costs just the outward and return trip and the final end test.
Otherwise the selected route receives the modified tape. -/
noncomputable section
namespace DyadicRank.MomentPeel
open Batch (bits)
open MomentChoice (Reply)
open MomentWire (Cells probe probe_eq)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n p : ℕ}

/-- Logical allowance for the two label/flag scans, nonempty
rows, closure, the restricted views and the final switches. -/
def visits (h p : ℕ) := (12+(2+p))*(Cache.Slots.transfer h h+h+2)

def setup (N : Input n) (p : ℕ) :=
  (MomentTwin.discover N).2 + (n+1+Arena.entries N)*visits (bits n) p

def moves (n : ℕ) := 3*space n+1+traffic n

def run (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) : Reply n M p :=
  let a := probe (space n) s
  if a.1 then
    let b := scan N s
    let y := route o N M w b.1 b.2.1
    (y.1,setup N p + (a.2+b.2.2) + y.2)
  else (none,a.2)

theorem short (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (s : Cells) (h : s.length < space n) :
    run o N M w s = (none,3*s.length+1) := by
  obtain ⟨ht,hc⟩ := probe_eq (space n) s
  simp only [run,ht,decide_eq_true_eq,ite_eq_right (not_le.mpr h),hc,min_eq_right h.le]

theorem proceed (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (s : Cells) (h : space n ≤ s.length) :
    let y := route o N M w (colour N) (scan N s).2.1
    run o N M w s = (y.1,setup N p + moves n + y.2) := by
  obtain ⟨ht,hc⟩ := probe_eq (space n) s
  obtain ⟨hr,_,hv⟩ := scan_spec N h
  simp only [run,ht,decide_eq_true h,ite_eq_left rfl,hc,min_eq_left h,hr,hv,moves]

end DyadicRank.MomentPeel
