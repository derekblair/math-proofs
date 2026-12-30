import MathProofs.HasseJump.FlatTape
import MathProofs.HasseJump.OrientQueryTime

/-! # Polynomial cost of orientation on the original palette -/

namespace HasseJump.Clique.Flat
open HasseTreedepth Param Slots.Syntax
open Slots.Syntax.Orientation (Frame Stack Data input pts_blocks)
open Slots.Syntax.Compiler (annotate pts_annotate)

variable {M : CostModel}

theorem pts_flip {A : Type} [Code A] {p : A → PosetCode} {u : A → Frame} {i j : A → ℕ}
    (hp : PTS M p) (hu : PTS M u) (hi : PTS M i) (hj : PTS M j) :
    PTS M fun a => flipBit (p a) (u a) (i a) (j a) := by
  have pair : PTS M fun q : A × (ℕ × ℕ) × (ℕ × ℕ) => q.2 := PTS.snd
  have l := PTS.eq' pair.fst'.snd' (pts_up hi)
  have r := PTS.eq' pair.snd'.snd' (pts_up hj)
  have edge := pts_entry (pts_up (hp.comp pts_coverRows)) pair.snd'.fst' pair.fst'.fst'
  exact pts_anyB (PTS.product' hu hu) (l.and' (r.and' edge))

theorem pts_block : PTS M fun q : PosetCode × Stack × Slots.Syntax.Compiler.Node => block q.1 q.2.1 q.2.2 := by
  have q : PTS M fun q : PosetCode × Stack × Slots.Syntax.Compiler.Node => q := PTS.ident
  have o := q.snd'.snd'.snd'
  have i := o.snd'.fst'
  have j := o.snd'.snd'
  have us := PTS.getD' q.snd'.fst' (PTS.const 0) []
  have b := (o.fst'.eq' (PTS.const 4)).and' (pts_flip q.fst' us i j)
  exact (o.fst'.pair ((PTS.cond' b j i).pair (PTS.cond' b i j))).cons' (PTS.const [])

theorem pts_translate : PTS M translate := by
  have p : PTS M fun q : Data => q.1 := PTS.fst
  have k : PTS M fun q : Data => q.2.1 := PTS.snd.fst'
  have tape : PTS M fun q : Data => (annotate q.2.2).2 :=
    (PTS.snd.snd'.comp pts_annotate).snd'
  have run := (p.pair tape).comp (pts_blocks block pts_block)
  exact k.pair ((p.comp pts_N).pair run.snd')

variable {p : Poset} {k : ℕ} {t : Term (Fin p.code.N) (Fin k)}

theorem translated (height : p.code.height ≤ 2) (ht : t.Presents false (und (Covers p.code.rel))) :
    translate (input p t) = source (direct (Covers p.code.rel) t) ∧
    (direct (Covers p.code.rel) t).Presents true (Covers p.code.rel) ∧
    (translate (input p t)).2.2.length = (named t).length := by
  have eq : translate (input p t) = source (direct (Covers p.code.rel) t) :=
    translate_eq (P := p.code) ht.1
  refine ⟨eq,presents (shallow height) ht,?_⟩
  rw [eq]
  simp only [source,named,encode_length,size]

end HasseJump.Clique.Flat
