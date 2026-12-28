import MathProofs.DyadicRank.MomentDensityParts
import MathProofs.DyadicRank.MomentPeelQuarters
import MathProofs.DyadicRank.MomentPeelGap

/-! Pay the two-label side at the tested multiplier six. The
remainder can use the two blank levels of the quarter example. -/
noncomputable section
namespace DyadicRank.MomentDensity
open Batch (bits)
open MomentIsland (part Closed)
open MomentLocal (quota reduced)
open MomentPeel (Quarters quarter_cost)
open MomentTrial (Colour)
open MomentTwin (Undirected)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n h r t M a : ℕ} {N : Input n} {f : Colour n} {o : Order (Fin n)} {w : Rows n 3}

theorem pay (hz : 1 ≤ n) (ht : 7 ≤ t) (hr : t ≤ r)
    (he : n*(7*r^3+1) ≤ Arena.entries N) (ha : a+4 ≤ (7*t^3+1)*(t-7)) :
    2*(n+1)+Arena.entries N+6*Arena.entries N+n*a ≤ Arena.entries N*r := by
  let e := Arena.entries N
  have hd : n*(7*t^3+1) ≤ e :=
    (Nat.mul_le_mul_left n (Nat.add_le_add_right
      (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left hr 3)) 1)).trans he
  have hs : n*a+4*n ≤ e*(r-7) := by
    calc
      _ = n*(a+4) := by ring
      _ ≤ n*((7*t^3+1)*(t-7)) := Nat.mul_le_mul_left _ ha
      _ ≤ e*(r-7) := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul hd (Nat.sub_le_sub_right hr 7)
  have hx : e*(r-7)+7*e = e*r := by
    rw [Nat.mul_comm 7 e,← Nat.mul_add,Nat.sub_add_cancel (ht.trans hr)]
  change 2*(n+1)+e+6*e+n*a ≤ e*r
  omega

theorem two (hz : 1 ≤ n) (hf : Eligible N 2 f)
    (hs : MomentScout.score o (part N f true) M w ≤ n*a) :
    units o N M w ≤ 2*(n+1)+Arena.entries N+6*Arena.entries N+n*a := by
  have hh : 1 ≤ bits n := by
    by_contra h
    have ha := Batch.lt_two_pow n
    rw [show bits n = 0 by omega,pow_zero] at ha
    omega
  refine (tested o M w hh hf).trans ?_
  exact Nat.add_le_add (Nat.add_le_add_left
    (Nat.mul_le_mul_left 6 (Cache.Slots.Deferred.Direct.arcCount_le N)) _) hs

theorem stair (hf : Eligible N 2 f) (hs : Quarters (part N f true) 1 h o.vertices)
    (hd : depth o = h+2) (ht : 2^depth o = n) (hr : 471 ≤ r)
    (he : n*(7*r^3+1) ≤ Arena.entries N) (M : ℕ) (w : Rows n 3) :
    units o N M w ≤ Arena.entries N*r := by
  have hc := quarter_cost 6 339111536425 hs hd ht (by decide)
  have hz : 1 ≤ n := (show 0 < 2^depth o by positivity).trans_eq ht
  exact (two hz hf (cover (o := o) M w hc)).trans
    (pay hz (by decide : 7 ≤ 471) hr he (by decide))

theorem stair_live (hf : Eligible N 2 f) (hs : Quarters (part N f true) 1 h o.vertices)
    (hd : depth o = h+2) (ht : 2^depth o = n) (hr : 27 ≤ r)
    (he : n*(7*r^3+1) ≤ Arena.entries N) (hg : reduced (part N f true) M w = part N f true) :
    units o N M w ≤ Arena.entries N*r := by
  have hc := quarter_cost 2 2391485 hs hd ht (by decide)
  have hz : 1 ≤ n := (show 0 < 2^depth o by positivity).trans_eq ht
  exact (two hz hf (unfiltered (o := o) hc hg)).trans (pay hz (by decide : 7 ≤ 27) hr he (by decide))

theorem bypass (hn : ∀ x, x ∉ N x) (hu : Undirected N) (hc : Closed N f)
    (hp : Parts N f 2) (hs : Quarters (part N f true) 1 h o.vertices)
    (hd : depth o = h+2) (ht : 2^depth o = n) (hr : 471 ≤ r)
    (he : Arena.entries N = n*(7*r^3+1)) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hb : MomentPeel.Blocked N) (hl : MomentDuo.Large o N M w r) :
    r*units o N M w < MomentPeel.request o N M w ∧
      ∀ s : Cells, Priced o N M w s (Arena.entries N*r) := by
  have hz : 1 ≤ n := (show 0 < 2^depth o by positivity).trans_eq ht
  have ha := stair (multipartite hn hu hc hp) hs hd ht hr he.ge M w
  have hq : units o N M w ≤ quota n (Arena.entries N) r 3 := ha.trans (Nat.le_add_right _ _)
  exact ⟨(Nat.mul_le_mul_left _ hq).trans_lt (MomentPeel.gap o hw hb hz (by omega) he.le hl).1,
    priced hn hm hw (by decide) ha⟩

end DyadicRank.MomentDensity
