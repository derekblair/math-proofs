import MathProofs.HasseJump.CountWindowTip
import MathProofs.HasseJump.CountTipCost
import MathProofs.HasseJump.BinarySchedule

/-! # Polynomial cost of the full test at a tip

Both sign components use the existing costed binary sum. The matching
test uses two nested scans, including on arbitrary input sheets.
-/

namespace HasseJump.CountProgram.Window.Catalog
open HasseTreedepth Param Certificate
open Targets (Weights probes)
open Binary (Edge Word)
open Scores (Pair)

variable {M : CostModel} {A : Type} [Code A]

namespace Tip

private theorem pts_matching {xs : A → List Edge} (h : PTS M xs) :
    PTS M fun a => matching (xs a) := by
  have x : PTS M fun q : (A × Edge) × Edge => q.1.2 := PTS.fst.snd'
  have last := PTS.eq' x.snd' PTS.snd.snd'
  have check : PTS M fun q : (A × Edge) × Edge => consistent q.1.2 q.2 :=
    PTS.cond' (PTS.eq' x.fst' PTS.snd.fst') last last.not'
  exact pts_allB h (pts_allB (pts_up h) check)

private theorem pts_bits {b g : A → List ℕ} {xs : A → List Edge}
    (hb : PTS M b) (hg : PTS M g) (h : PTS M xs) :
    PTS M fun a => bits (b a) (g a) (xs a) := by
  have i : PTS M fun q : (A × ℕ) × Edge => q.1.2 := PTS.fst.snd'
  have head := pts_anyB (pts_up h) (PTS.eq' PTS.snd.snd' i)
  have tail := pts_anyB (pts_up h) (PTS.eq' PTS.snd.fst' i)
  exact pts_mk hg
    (PTS.map₂ (F := fun a i => (xs a).any fun e => decide (e.2 = i)) hb head)
    (PTS.map₂ (F := fun a i => (xs a).any fun e => decide (e.1 = i)) hb tail)

private theorem pts_totalWeight {w : A → Weights} {xs : A → List Edge}
    (hw : PTS M w) (h : PTS M xs) :
    PTS M fun a => totalWeight (w a) (xs a) := by
  have ys := PTS.map₂ (F := fun a (e : Edge) => Scores.readWeight (w a) e.1 e.2)
    h (Scores.pts_read (pts_up hw) PTS.snd.fst' PTS.snd.snd')
  have pos := PTS.map₂ (F := fun _ (p : Pair) => p.1) ys PTS.snd.fst'
  have neg := PTS.map₂ (F := fun _ (p : Pair) => p.2) ys PTS.snd.snd'
  exact (pos.comp Binary.pts_sum).pair (neg.comp Binary.pts_sum)

private theorem pts_line {w : A → Weights} {b g : A → List ℕ}
    {us : A → List Probe} {x : A → Key}
    (hw : PTS M w) (hb : PTS M b) (hg : PTS M g) (hu : PTS M us) (hx : PTS M x) :
    PTS M fun a => line (w a) (b a) (g a) (us a) (x a) := by
  have q : PTS M fun p : A × Probe => p.2 := PTS.snd
  have l := PTS.getD' (pts_up hg) (pts_idx (pts_up hb) q.fst'.fst') 0
  have r := PTS.getD' (pts_up hg) (pts_idx (pts_up hb) q.fst'.snd') 0
  have f : PTS M fun p : A × Probe => forward (b p.1) (g p.1) p.2 :=
    q.snd'.not'.or' (PTS.le' l r)
  have t : PTS M fun p : A × Probe => chosen (b p.1) (g p.1) p.2 :=
    q.snd'.and' (PTS.eq' l r)
  have mask := PTS.map₂ (F := fun a => permissions (b a) (g a)) hu
    (t.not'.pair (q.snd'.not'.or' t))
  have xs : PTS M fun a => hits (b a) (g a) (us a) :=
    PTS.map₂ (F := fun _ (u : Probe) => u.1)
      (PTS.filter₂ (P := fun a => chosen (b a) (g a)) hu t) PTS.snd.fst'
  have ok := (pts_allB hu f).and' (pts_matching xs)
  have state := pts_stateEq (pts_bits hb hg xs) hx.fst'
  have value := ((pts_totalWeight hw xs).pair hx.snd').comp Scores.pts_equal
  have k := (hg.comp Targets.pts_classCount).add (PTS.length' xs)
  have term := ((PTS.const (1,0)).pair ((PTS.const (1,0)).pair k)).comp Targets.pts_productTerm
  exact PTS.cond' ok (Targets.pts_mark mask (PTS.cond' (state.and' value) term (PTS.const [])))
    (PTS.const [])

end Tip

abbrev LeafInput := ℕ × Weights × Word × List ℕ × Key

theorem pts_leafLine :
    PTS M fun q : LeafInput => leafLine q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  have us : PTS M fun q : LeafInput => probes q.1 q.2.2.1 :=
    (PTS.fst.pair PTS.snd.snd'.fst').comp Targets.pts_probes
  have x : PTS M fun q : LeafInput => q.2.2.2.2 := PTS.snd.snd'.snd'.snd'
  exact Tip.pts_line PTS.snd.fst' PTS.snd.snd'.snd'.fst' (pts_g x.fst') us x

end HasseJump.CountProgram.Window.Catalog
