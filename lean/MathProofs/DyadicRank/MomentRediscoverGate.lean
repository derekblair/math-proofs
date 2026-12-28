import MathProofs.DyadicRank.MomentPostOverlay
import MathProofs.DyadicRank.MomentRediscoverSolve

/-! Probe the selector prefix before changing any cells. After the
stack has been popped its contents are disposable. The chosen solver
takes this same tape as its arbitrary initial bank. -/
noncomputable section
namespace DyadicRank.MomentRediscover
open MomentChoice (Reply)
open MomentLocal (reduced)
open MomentWire (Cells probe probe_eq port answerBits)
open MomentPost (space scan block)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M : ℕ}

def run (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) : Reply n M p :=
  let G := (MomentPrune.build N M w).1
  let a := probe (space o G p) s
  if a.1 then
    let z := scan o G p s
    let y := route o N G M w z.row[2+p]! z.tape
    (y.1,extra G + (a.2+z.moves) + (MomentFusion.fee o N M w+y.2))
  else (none,extra G + a.2 + MomentFusion.fee o N M w)

def moves (o : Order (Fin n)) (G : Input n) (p : ℕ) :=
  3*space o G p+1 + (2^depth o-1)*(8*block G p)

theorem short (o : Order (Fin n)) (N : Input n) (w : Rows n p)
    (hw : ∀ j, small M (w j)) (s : Cells) (h : s.length < space o (reduced N M w) p) :
    run o N M w s = (none,extra (reduced N M w) + (3*s.length+1) + MomentFusion.fee o N M w) := by
  have hg : (MomentPrune.build N M w).1 = reduced N M w := (MomentPrune.build_spec N hw).1
  obtain ⟨ht,hc⟩ := probe_eq (space o (reduced N M w) p) s
  simp only [run,hg,ht,decide_eq_true_eq,ite_eq_right (not_le.mpr h),hc,min_eq_right h.le]

theorem proceed (o : Order (Fin n)) (N : Input n) (w : Rows n p)
    (hw : ∀ j, small M (w j)) (s : Cells) (h : space o (reduced N M w) p ≤ s.length) :
    let G := reduced N M w
    let y := solve o N M w (scan o G p s).tape
    run o N M w s = (y.1,extra G + moves o G p + y.2) := by
  have hg : (MomentPrune.build N M w).1 = reduced N M w := (MomentPrune.build_spec N hw).1
  obtain ⟨ht,hc⟩ := probe_eq (space o (reduced N M w) p) s
  obtain ⟨hr,_,hv⟩ := MomentPost.scan_spec o (reduced N M w) p h
  simp only [run,hg,ht,decide_eq_true h,ite_eq_left rfl,hc,min_eq_left h,hr,hv,moves,solve]

theorem port_le (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    port n M p ≤ request o N M w := by
  dsimp only [request,MomentFusion.demand,MomentChoice.request]
  split
  · exact le_rfl
  · split
    · exact le_rfl
    · exact le_max_right _ _

theorem stack_le (o : Order (Fin n)) (N : Input n) (w : Rows n p) (hm : 1 ≤ M) (hp : 0 < p) :
    space o (reduced N M w) p ≤ request o N M w :=
  (MomentPost.overlay o _ hm hp).trans ((le_max_right _ _).trans (port_le o N M w))

theorem run_iff (o : Order (Fin n)) (N : Input n) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) (s : Cells) :
    (run o N M w s).1 ≠ none ↔ request o N M w ≤ s.length := by
  by_cases h : space o (reduced N M w) p ≤ s.length
  · have hk := (MomentPost.scan_spec o (reduced N M w) p h).2.1
    rw [proceed o N w hw s h]
    exact (solve_iff o N w hw _).trans (by rw [hk.size])
  · rw [short o N w hw s (lt_of_not_ge h)]
    exact iff_of_false (fun g => g rfl) (fun g => h ((stack_le o N w hm hp).trans g))

end DyadicRank.MomentRediscover
