import MathProofs.HasseJump.AnchorPadding

/-! # Polynomial cost from the item list through the lifted query -/

namespace HasseJump.AnchorOrder
open HasseTreedepth Param

variable {M : CostModel}

theorem pts_beta {A : Type} [Code A] {E : A → List Item} {I : A → ℕ}
    (es : PTS M E) (i : PTS M I) : PTS M fun a => beta (E a) (I a) := by
  exact PTS.sum' (PTS.map₂ (F := fun a (e : Item) =>
    bif decide (e.2.1 ≤ I a) then e.2.2 else 0) es
      (PTS.cond' (PTS.le' PTS.snd.snd'.fst' (pts_up i)) PTS.snd.snd'.snd' (PTS.const 0)))

theorem pts_amount : PTS M fun a : Request × ℕ => amount a.1 a.2 := by
  have w : PTS M fun a : Request × ℕ => a.1 := PTS.fst
  have i : PTS M fun a : Request × ℕ => a.2 := PTS.snd
  have p := w.snd'.fst'
  have es := w.snd'.snd'.snd'
  have head := ((p.sub w.snd'.snd'.fst').sub (PTS.const 1)).sub (pts_beta es (PTS.const 0))
  have diff := (pts_beta es i).sub (pts_beta es (i.sub (PTS.const 1)))
  have pads := PTS.cond' (PTS.eq' i (PTS.const 0)) head ((p.sub (PTS.const 1)).sub diff)
  have item := PTS.getD' es (i.sub w.fst') (0,0,0)
  exact PTS.cond' (PTS.lt' i w.fst') pads (item.snd'.snd'.sub (PTS.const 1))

theorem pts_expand : PTS M expand := by
  have k : PTS M fun w : Request => w.1 := PTS.fst
  have es : PTS M fun w : Request => w.2.2.2 := PTS.snd.snd'.snd'
  have windows := PTS.map₂ (F := fun _ (e : Item) => (e.1,e.2.1)) es
    (PTS.snd.fst'.pair PTS.snd.snd'.fst')
  have block : PTS M fun a : Request × ℕ => copies a.2 (amount a.1 a.2) :=
    PTS.map₂ (F := fun (a : Request × ℕ) (_ : ℕ) => a.2)
      (PTS.range' pts_amount) PTS.fst.snd'
  have owners := PTS.flatMap₂ (F := fun w i => copies i (amount w i))
    (PTS.range' (k.add (PTS.length' es))) block
  exact k.pair (windows.pair owners)

noncomputable def build (w : Request) := query (expand w)

theorem pts_build : PTS M build := (pts_expand (M := M)).comp pts_query

theorem build_count (w : Request) :
    Modulator.countTarget (build w) = Nat.card (Numberings (edge (expand w))) :=
  query_numberings (expand w)

theorem build_param (w : Request) : Modulator.forests.param (build w) = 2*w.1 := by
  change (doubleList (List.range w.1)).length = _
  rw [Modulator.length_double,List.length_range]

end HasseJump.AnchorOrder
