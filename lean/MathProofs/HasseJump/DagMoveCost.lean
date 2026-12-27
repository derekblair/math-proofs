import MathProofs.HasseJump.DagTape
import MathProofs.HasseJump.CountDistinct

/-! # Time for representative lookups, cross links and the two moves -/
namespace HasseJump.Clique.Slots.Syntax.Shortcut
open HasseTreedepth Param
open Orientation (Frame pts_digit)
variable {A : Type} [Code A] {M : CostModel} {U V : A → Frame} {N X : A → ℕ}
  {B : A → Bool} {P : A → PosetCode}

theorem pts_atVertex (us : PTS M U) (x : PTS M X) :
    PTS M fun a => atVertex (U a) (X a) := by
  have rows := PTS.filter₂ (P := fun a (v : ℕ × ℕ) => decide (v.1 = X a)) us
    (PTS.eq' PTS.snd.fst' (pts_up x))
  exact (PTS.getD' rows (PTS.const 0) (0,0)).snd'

theorem pts_witness (us : PTS M U) (x : PTS M X) :
    PTS M fun a => witness (U a) (X a) := by
  have rows := PTS.filter₂ (P := fun a (v : ℕ × ℕ) => decide (v.2 = X a)) us
    (PTS.eq' PTS.snd.snd' (pts_up x))
  exact (PTS.getD' rows (PTS.const 0) (0,0)).fst'

private theorem pts_dedup : PTS M fun xs : List ℕ => xs.dedup := by
  let cmp := fun x y : ℕ => decide (x = y)
  refine (CountProgram.Distinct.pts_keep cmp (PTS.eq' PTS.fst PTS.snd)).of_eq fun xs => ?_
  have h := CountProgram.Distinct.decode cmp id (fun x y => by simp [cmp]) xs
  simpa only [List.map_id] using h.symm

theorem pts_occupied (n : PTS M N) (us : PTS M U) :
    PTS M fun a => occupied (N a) (U a) := by
  have mem : PTS M fun q : A × ℕ => present (U q.1) q.2 :=
    pts_anyB (F := fun z : (A × ℕ) × ℕ × ℕ => decide (z.2.1 = z.1.2))
      (pts_up us) (PTS.eq' PTS.snd.fst' PTS.fst.snd')
  have support := PTS.filter₂ (P := fun a => present (U a)) (PTS.range' n) mem
  exact (PTS.map₂ (F := fun a => atVertex (U a)) support
    (pts_atVertex (pts_up us) PTS.snd)).comp pts_dedup

theorem pts_reroute (n : PTS M N) (b : PTS M B) (us : PTS M U) (vs : PTS M V) :
    PTS M fun a => reroute (N a) (B a) (U a) (V a) := by
  have first := PTS.map₂ (F := fun a i => (3,i,atVertex (V a) (witness (U a) i)))
    (Frontier.pts_reverse (pts_occupied n us))
    ((PTS.const 3).pair (PTS.snd.pair (pts_atVertex (pts_up vs) (pts_witness (pts_up us) PTS.snd))))
  have last := PTS.map₂ (F := fun a i => (3,i,i + (1+(B a).toNat)))
    (Frontier.pts_reverse (pts_occupied n vs))
    ((PTS.const 3).pair (PTS.snd.pair (PTS.snd.add ((PTS.const 1).add (pts_up (pts_digit b))))))
  exact PTS.append' first last

theorem pts_crosses {Q : A → ℕ × ℕ} (p : PTS M P) (us : PTS M U) (q : PTS M Q) :
    PTS M fun a => crosses (P a) (U a) (Q a) := by
  have ne := (PTS.eq' (q.fst'.mod (PTS.const 3)) (q.snd'.mod (PTS.const 3))).not'
  have z : PTS M fun a : A × (ℕ × ℕ) × ℕ × ℕ => a.2 := PTS.snd
  have i := PTS.eq' z.fst'.snd' (pts_up q.fst')
  have j := PTS.eq' z.snd'.snd' (pts_up q.snd')
  have arc := pts_entry (pts_up (p.comp pts_coverRows)) z.fst'.fst' z.snd'.fst'
  exact ne.and' (pts_anyB (PTS.product' us us) (i.and' (j.and' arc)))

theorem pts_connect (p : PTS M P) (us : PTS M U) :
    PTS M fun a => connect (P a) (U a) := by
  have ks := pts_occupied (p.comp pts_N) us
  have pairs := PTS.filter₂ (P := fun a => crosses (P a) (U a)) (PTS.product' ks ks)
    (pts_crosses (pts_up p) (pts_up us) PTS.snd)
  exact PTS.map₂ (F := fun (_ : A) (v : ℕ × ℕ) => (4,v.1,v.2))
    (Frontier.pts_reverse pairs) ((PTS.const 4).pair PTS.snd)

end HasseJump.Clique.Slots.Syntax.Shortcut
