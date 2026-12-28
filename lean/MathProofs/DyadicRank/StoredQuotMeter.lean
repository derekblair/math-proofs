import MathProofs.DyadicRank.StoredQuotCount
import MathProofs.DyadicRank.MomentSepCounter
import MathProofs.DyadicRank.TileController

/-! Two row tallies, one full product and one accumulator step.
No running total or individual product can exceed the final count. -/
namespace DyadicRank.StoredQuot
open MomentSep (tally tally_eq)
open Route (Panel)
open Sieve.Pinned.Discovery (keys)
variable {n w : ℕ}

def meter (w : ℕ) (b c : Panel n) : List (Fin n) → ℕ × ℕ
  | [] => (0,0)
  | a::xs =>
    let x := tally w (keys b a)
    let y := tally w (keys c a)
    let z := Wide.multiply w x.1 w y.1
    let u := meter w b c xs
    let s := Bits.adc w z.1 u.1 0
    (s.1,x.2+y.2+z.2+u.2+s.2)

def volume (b : Panel n) (xs : List (Fin n)) :=
  (xs.map fun i => (keys b i).length).sum

def score (b c : Panel n) (xs : List (Fin n)) :=
  (xs.map fun i => (keys b i).length * (keys c i).length).sum

def columns (w m e f : ℕ) := (e+f)*w + m*(2*w*w+w)

theorem meter_eq (b c : Panel n) (hb : ∀ i, (keys b i).length < 2^w)
    (hc : ∀ i, (keys c i).length < 2^w) (xs : List (Fin n)) (hs : score b c xs < 2^w) :
    meter w b c xs = (score b c xs,columns w xs.length (volume b xs) (volume c xs)) := by
  induction xs with
  | nil => simp [meter,score,columns,volume]
  | cons a xs ih =>
    have he : score b c (a::xs) = (keys b a).length * (keys c a).length + score b c xs := by
      simp only [score,List.map_cons,List.sum_cons]
    rw [he] at hs
    have hp := Wide.multiply_spec w _ w _ (hb a) (hc a) (by omega)
    have hu := Bits.adc_spec w ((keys b a).length * (keys c a).length) (score b c xs) 0
      (by omega) (by omega) (by decide)
    simp only [meter,tally_eq _ (hb a),tally_eq _ (hc a),hp,ih (by omega),hu,
      Nat.add_zero,he,volume,List.map_cons,List.sum_cons,List.length_cons,columns,
      Prod.mk.injEq,eq_self_iff_true,true_and]
    <;> ring

end DyadicRank.StoredQuot
