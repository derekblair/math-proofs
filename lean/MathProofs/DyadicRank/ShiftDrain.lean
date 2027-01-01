import MathProofs.DyadicRank.ShiftWriter

/-! The phase bit now selects right shifts. The low-cell carry
controls the loop. Its termination measure is the bank itself.
Trace and the charge are proof data only. -/
noncomputable section
namespace DyadicRank.Radix.PrimeTape.Shift
open Arena
variable {W : Type} {L b k B : ℕ} {u : Word L}

/-- The last probe charges b zero-extended inputs even for a bank
of length zero. Read the result but leave the modulus in place. -/
def stopUnits (b k : ℕ) (u : Word L) := 2 + b + b*(taps false).2 + (sense b u).2 + k

/-- Phase read, branch, carry test, recovery, distributed bank shift
and a read and a write of each CRT register. -/
def popUnits (b k : ℕ) (u : Word L) :=
  2 + (sense b u).2 + (recover b u).2 + shiftUnits L + 4*k

inductive Trace (b k : ℕ) : Word L → ℕ → Prop
  | stop {x : Word L} (ht : (sense b x).1 = false) :
      Trace b k x (stopUnits b k x)
  | more {x : Word L} {c : ℕ} (ht : (sense b x).1 = true)
      (hp : (recover b x).1.Prime) (hd : (popCell b x).val < x.val)
      (tail : Trace b k (popCell b x) c) : Trace b k x (popUnits b k x + c)

def ReadyBank (b k : ℕ) (u : Word L) : Prop := ∃ c, Trace b k u c

theorem nextCell (g : ReadyBank b k u) (ht : (sense b u).1 = true) :
    (recover b u).1.Prime ∧ (popCell b u).val < u.val ∧ ReadyBank b k (popCell b u) := by
  obtain ⟨c,h⟩ := g
  cases h with
  | stop he => cases ht.symm.trans he
  | more _ hp hd tail => exact ⟨hp,hd,_,tail⟩

/-- Only the bank, two CRT registers and workspace vary between
iterations. The unused position in Live has width zero. -/
def drainBank (b B : ℕ) (ask : Query W) (u : Word L) (v : Live W 0 k)
    (g : ReadyBank b k u) : Live W 0 k :=
  if ht : (sense b u).1 = true then
    drainBank b B ask (popCell b u)
      (updateLive b B ask ⟨(recover b u).1,(nextCell g ht).1⟩ (narrow 0 0) v)
      (nextCell g ht).2.2
  else v
termination_by u.val
decreasing_by exact (nextCell g ht).2.1

theorem drain_stop (B : ℕ) (ask : Query W) (v : Live W 0 k)
    (g : ReadyBank b k u) (ht : (sense b u).1 = false) :
    drainBank b B ask u v g = v := by
  rw [drainBank]
  split
  · rename_i he
    cases he.symm.trans ht
  · rfl

theorem drain_more (B : ℕ) (ask : Query W) (v : Live W 0 k)
    (g : ReadyBank b k u) (ht : (sense b u).1 = true) (q : Entry)
    (hq : (recover b u).1 = q.val) (gt : ReadyBank b k (popCell b u)) :
    drainBank b B ask u v g =
      drainBank b B ask (popCell b u) (updateLive b B ask q (narrow 0 0) v) gt := by
  have he : (⟨(recover b u).1,(nextCell g ht).1⟩ : Entry) = q := Subtype.ext hq
  rw [drainBank,dite_eq_left ht,he]

def leftUnits (b L k i : ℕ) := i*(7*L+4*k+2*b+2) + k+5*b+2

theorem trace_prefix {qs : List ℕ} (h : ∀ q ∈ qs, q.Prime) (hb : ∀ q ∈ qs, q ≤ 2^b)
    (k i : ℕ) (hi : i ≤ qs.length) (hl : b*i ≤ L) :
    Trace b k (atPrefix b L qs i) (leftUnits b L k i) := by
  induction i with
  | zero =>
    have he := empty b L qs
    have hc : leftUnits b L k 0 = stopUnits b k (atPrefix b L qs 0) := by
      simp only [leftUnits,stopUnits,taps_spec,he]
      ring
    rw [hc]
    exact Trace.stop (congrArg Prod.fst he)
  | succ i ih =>
    obtain ⟨hs,hr,hu,hd⟩ := read_succ h hb hi hl
    have hp : (recover b (atPrefix b L qs (i+1))).1.Prime := by
      rw [hr]
      exact h _ (List.getElem_mem (show i < qs.length from hi))
    have hc : leftUnits b L k (i+1) =
        popUnits b k (atPrefix b L qs (i+1)) + leftUnits b L k i := by
      simp only [leftUnits,popUnits,shiftUnits_eq,hs,hr]
      ring
    rw [hc]
    refine Trace.more (congrArg Prod.fst hs) hp hd ?_
    rw [hu]
    exact ih (Nat.le_of_lt hi) ((Nat.mul_le_mul_left b (Nat.le_succ i)).trans hl)

end DyadicRank.Radix.PrimeTape.Shift
