import MathProofs.DyadicRank.MomentWireServe
import MathProofs.DyadicRank.MomentKeyPrice

/-! No rank or size certificate is an input to admission. Use the
measured instruction count and probe both tapes before the first write. -/
noncomputable section
namespace DyadicRank.MomentWire
open MomentEmit (sizeUp)
open MomentKey (program)
open Sieve.Pinned (Rows)
open Cache.Slots.Deferred.Direct (outputBits)
variable {n p : ℕ}

def length (o : Order (Fin n)) (N : Route.Input n) (p : ℕ) :=
  (sizeUp (program o N p).expr).length

theorem length_eq (o : Order (Fin n)) (N : Route.Input n) (p : ℕ) :
    length o N p = (program o N p).expr.size :=
  (MomentEmit.sizeUp_ok _).length

def cap (o : Order (Fin n)) (N : Route.Input n) (p : ℕ) :=
  min (3*depth o+2) (length o N p)

def need (o : Order (Fin n)) (N : Route.Input n) (M p : ℕ) :=
  space n (cap o N p) (length o N p) M p

def prepare (o : Order (Fin n)) (N : Route.Input n) (M p : ℕ) :=
  MomentKey.cost o N p + ((MomentLevel.directory o N).2 +
    MomentEmit.fee M (sizeUp (program o N p).expr))

def test (F J : ℕ) (s t : Cells) :=
  let x := probe F s
  let y := probe J t
  (x.1 && y.1,x.2+y.2)

theorem test_eq (F J : ℕ) (s t : Cells) :
    (test F J s t).1 = true ↔ F ≤ s.length ∧ J ≤ t.length := by
  simp [test,(probe_eq F s).1,(probe_eq J t).1]

theorem test_cost (F J : ℕ) (s t : Cells) :
    (test F J s t).2 = 3*min F s.length+3*min J t.length+2 := by
  dsimp only [test]
  rw [(probe_eq F s).2,(probe_eq J t).2]
  omega

def run (o : Order (Fin n)) (N : Route.Input n) (M : ℕ) (w : Rows n p) (s t : Cells) :
    Option (Result (outputBits n M p+1)) × ℕ :=
  let z := test (need o N M p) (port n M p) s t
  let c := prepare o N M p + z.2
  if z.1 then
    let y := serve (cap o N p) (length o N p) M (program o N p).expr w s t
    (some y,c+y.cost)
  else (none,c)

theorem run_iff (o : Order (Fin n)) (N : Route.Input n) (M : ℕ) (w : Rows n p) (s t : Cells) :
    (run o N M w s t).1 ≠ none ↔ need o N M p ≤ s.length ∧ port n M p ≤ t.length := by
  rw [← test_eq]
  cases h : (test (need o N M p) (port n M p) s t).1 <;> simp [run,h]

theorem refused (o : Order (Fin n)) (N : Route.Input n) (M : ℕ) (w : Rows n p) (s t : Cells)
    (h : ¬ (need o N M p ≤ s.length ∧ port n M p ≤ t.length)) :
    run o N M w s t = (none,prepare o N M p +
      (3*min (need o N M p) s.length+3*min (port n M p) t.length+2)) := by
  simp only [run,ite_eq_right (mt (test_eq _ _ _ _).mp h),test_cost]

end DyadicRank.MomentWire
