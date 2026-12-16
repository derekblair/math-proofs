import MathProofs.RankC4.Search
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr

/-! Deterministic table evaluation. A record is an indexed word operation,
including a lookup or update. All entries at a fixed stage are shared.
The charges count table sweeps, not reductions of Lean expressions. -/
noncomputable section
namespace RankC4
open Finset
open scoped Classical

/-- A base table has q bins. Reserve q² records there too.
At positive dimension, q recursive slices precede q contributions
to each of q bins at each of q^(t+1) labels. -/
def histogramWork (q : ℕ) : ℕ → ℕ
  | 0 => q^2
  | t+1 => q * histogramWork q t + q^2 * q^(t+1)

theorem histogram_work (q t : ℕ) : histogramWork q t = (t+1)*q^2*q^t := by
  induction t with
  | zero => simp [histogramWork]
  | succ t ih => rw [histogramWork, ih, pow_succ]; ring

def stage (q I t : ℕ) := 64 * ((t+1)*I + histogramWork q t)

/-- Three correlations. Each uses two forward transforms, q transforms
for backprojection, and one bin-product sweep. Also allow for the
degree transform, scalar reductions, witness scan and sorting. -/
def finish (q n I t : ℕ) :=
  64 * (I + if n^3 < q^t then n^3 else (q+4)*histogramWork q t)

def spanBits (q n : ℕ) := Nat.log 2 (q*n^3) + 2

def width (q n : ℕ) := 32 * spanBits q n

/-- Record budget summed over the actual sequence of tested dimensions.
The cutoff check is charged a full stage even if no table is built. -/
def records (q n I t : ℕ) (ts : List ℕ) :=
  (ts.map (stage q I)).sum + finish q n I t

lemma stage_sum (q I t : ℕ) (ts : List ℕ) (hq : 1 < q)
    (h : ∀ s ∈ ts, s ≤ t) :
    (ts.map (stage q I)).sum ≤ ts.length * stage q I t := by
  induction ts with
  | nil => simp
  | cons s ss ih =>
    have hs := h s (by simp)
    have he : stage q I s ≤ stage q I t := by
      simp only [stage, histogram_work]
      gcongr
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, add_comm]
    exact Nat.add_le_add (ih (fun u hu => h u (List.mem_cons_of_mem _ hu))) he

lemma finish_le (q n I t : ℕ) (hq : 1 < q) :
    finish q n I t ≤ (q+4) * stage q I t := by
  have hh : q^t ≤ histogramWork q t := by
    rw [histogram_work]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hi : I ≤ (t+1)*I := Nat.le_mul_of_pos_left _ (by omega)
  have hi' := hi.trans (Nat.le_mul_of_pos_left ((t+1)*I) (show 0 < q+4 by omega))
  unfold finish stage
  split
  next h =>
    have := lt_of_lt_of_le h (hh.trans (Nat.le_mul_of_pos_left _ (show 0 < q+4 by omega)))
    nlinarith
  next => nlinarith

lemma depth (q n t : ℕ) (hq : 1 < q) (ht : q^t ≤ q*n^3) :
    t + 2 ≤ spanBits q n := by
  exact Nat.add_le_add_right (Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((Nat.pow_le_pow_left hq t).trans ht)) 2

def allowance (q n I d : ℕ) :=
  64 * (q+4) * q^2 * spanBits q n ^ 2 * (I + q^d)

theorem records_le (q n I t d : ℕ) (ts : List ℕ) (hq : 1 < q)
    (ht : q^t ≤ q*n^3) (hd : t ≤ d) (hl : ts.length = t+1)
    (hm : ∀ s ∈ ts, s ≤ t) :
    records q n I t ts ≤ allowance q n I d := by
  have hs := depth q n t hq ht
  have hq' : 1 ≤ q^2 := Nat.pow_pos (by omega)
  have h1 : (t+1)+(q+4) ≤ (q+4)*spanBits q n := by nlinarith
  have h2 : I + q^2*q^t ≤ q^2*(I + q^d) := by
    rw [mul_add]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ hq')
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd))
  apply le_trans (Nat.add_le_add (stage_sum q I t ts hq hm) (finish_le q n I t hq))
  rw [hl, ← add_mul, stage, histogram_work]
  calc
    _ = (t+1+(q+4)) * (64*(t+1)*(I + q^2*q^t)) := by ring
    _ ≤ (q+4)*spanBits q n * (64*spanBits q n*(q^2*(I + q^d))) :=
      Nat.mul_le_mul h1 (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) h2)
    _ = _ := by unfold allowance; ring

variable {X Y : Type} [Fintype X] [Fintype Y]

def edges (A : Adj X Y) := ∑ i, (A i).card

def input (A : Adj X Y) := order X Y + edges A

variable [LinearOrder X] [LinearOrder Y] (K : Type) [Field K] [Fintype K] (A : Adj X Y)

def work :=
  let r := recover K A
  records (Fintype.card K) (order X Y) (input A) r.last.dim r.trace

theorem work_le :
    work K A ≤ allowance (Fintype.card K) (order X Y) (input A) (matrix K A).rank := by
  have h := recovered K A
  exact records_le _ _ _ _ _ _ Fintype.one_lt_card h.space (dimension K A)
    (by simpa [Frame.empty] using h.length) h.levels

/-- Charge four powers of the word size per indexed operation, including
deterministic search, key comparisons and schoolbook arithmetic. -/
def bitWork := work K A * width (Fintype.card K) (order X Y) ^ 4

theorem fast :
    bitWork K A ≤ (input A + Fintype.card K ^ (matrix K A).rank) *
      spanBits (Fintype.card K) (order X Y) ^ 6 *
        (64 * (Fintype.card K+4) * Fintype.card K ^ 2 * 32^4) := by
  apply (Nat.mul_le_mul_right _ (work_le K A)).trans
  unfold allowance width
  exact le_of_eq (by ring)

end RankC4
