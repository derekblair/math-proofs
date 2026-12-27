import MathProofs.HasseJump.ThinInput
import MathProofs.HasseTreedepth.Matrices

/-! # Charging the source digraph scan

The scan runs on the rectangular table with its two dimensions.
The numerical list is in exactly the same order as the typed edge list,
so its positions can also address the private vertices of each arc.
-/

namespace HasseJump.Thin.Grid
open HasseTreedepth Param

def scan (g : RawGrid) : SixCycle.Raw :=
  (count g,(List.range (count g) ×ˢ List.range (count g)).filter fun e =>
    arcBit g e.1 e.2)

theorem scan_eq (x : Grid) : scan x.raw = x.build.raw := by
  unfold scan
  rw [← List.map_coe_finRange_eq_range,List.map_product,List.filter_map] <;> rfl

variable {M : CostModel}

private theorem pts_endpoints {A : Type} [Code A] {G : A → RawGrid} {I : A → ℕ}
    (g : PTS M G) (i : PTS M I) :
    PTS M (fun a => incoming (G a) (I a)) ∧ PTS M (fun a => outgoing (G a) (I a)) ∧
    PTS M (fun a => setOfIndex (G a).1 (I a)) ∧ PTS M (fun a => rowOfIndex (G a).1 (I a)) ∧
    PTS M (fun a => side (G a).1 (I a)) ∧ PTS M (fun a => entryAt (G a) (I a)) := by
  have rank := i.sub (((PTS.const 2).mul g.fst').add (PTS.const 1))
  have b := rank.div (PTS.const 2)
  have c := b.div g.fst'
  have r := b.mod g.fst'
  have t := rank.mod (PTS.const 2)
  have d := PTS.getD' (PTS.getD' g.snd'.snd' c []) r 0
  have col := PTS.cond' (PTS.eq' d (PTS.const 0)) r (d.sub (PTS.const 1))
  have left := PTS.eq' t (PTS.const 0)
  exact ⟨PTS.cond' left (g.fst'.add col) r,
    PTS.cond' left r (g.fst'.add (col.add (PTS.const 1))),c,r,t,d⟩

theorem pts_arcBit : PTS M fun a : RawGrid × ℕ × ℕ => arcBit a.1 a.2.1 a.2.2 := by
  have g : PTS M fun a : RawGrid × ℕ × ℕ => a.1 := PTS.fst
  have i : PTS M fun a : RawGrid × ℕ × ℕ => a.2.1 := PTS.snd.fst'
  have j : PTS M fun a : RawGrid × ℕ × ℕ => a.2.2 := PTS.snd.snd'
  obtain ⟨_,outI,c,r,b,digitI⟩ := pts_endpoints g i
  obtain ⟨inJ,_,e,s,t,_⟩ := pts_endpoints g j
  have coreSize := ((PTS.const 2).mul g.fst').add (PTS.const 1)
  have marks := (PTS.le' g.fst' i).and' (PTS.lt' i j)
  have missing := (PTS.eq' b t).not'.and' (PTS.eq' digitI (PTS.const 0))
  have conflict := (PTS.eq' c e).and' ((PTS.eq' r s).not'.or' missing)
  exact PTS.cond' (PTS.lt' i coreSize)
    (PTS.cond' (PTS.lt' j coreSize) marks (PTS.eq' i inJ))
    (PTS.cond' (PTS.lt' j coreSize) (PTS.eq' outI j) conflict)

theorem pts_scan : PTS M scan := by
  have q : PTS M fun g : RawGrid => g.1 := PTS.fst
  have m : PTS M fun g : RawGrid => g.2.1 := PTS.snd.fst'
  have n : PTS M count :=
    (((PTS.const 2).mul q).add (PTS.const 1)).add ((PTS.const 2).mul (m.mul q))
  have xs := PTS.range' n
  exact n.pair (PTS.filter₂ (P := fun g e => arcBit g e.1 e.2) (xs.product' xs) pts_arcBit)

theorem pts_build : PTS M build := by
  have out : PTS M fun x : Grid => x.build.raw :=
    (pts_raw.comp pts_scan).of_eq fun x => (scan_eq x).symm
  exact out.recode fun _ => rfl

end HasseJump.Thin.Grid
