import MathProofs.HasseJump.BagLeafTraceDecode

/-! # Outputting the label of every position on the tree machine -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program
open HasseTreedepth Param Interior

variable {A X : Type} {same : X × X → Bool} {check : A × X × List X → Bool}

def render (same : X × X → Bool) (check : A × X × List X → Bool)
    (d : X) (q : (A × List X) × X) :=
  let result := lookup same check q
  (result.1,fill d q.1.2 result.2)

variable {n : ℕ} {c : Config n} {L : List (Cell n)} {a : A} {f : Cell n → X}

theorem render_eq (ok : Correct c L f a same check) (d : X) (v : Cell n) :
    render same check d ((a,L.map f),f v) =
      if v ∈ (scan c L).keys then (true,labelTape f ((scan c L).read v)) else (false,[]) := by
  unfold render
  rw [lookup_eq ok]
  split
  · rename_i m
    have b : Builds (system c L) L.toFinset.card v ((scan c L).read v) := read_builds m
    exact congrArg (Prod.mk true) (fill_write f d b)
  rfl

theorem render_tree (ok : Correct c L f a same check) (d : X) (v : Cell n) :
    unpack (render same check d ((a,L.map f),f v)).2 =
      if v ∈ (scan c L).keys then some (renameTree f ((scan c L).read v)) else none := by
  rw [render_eq ok]
  split
  · exact unpack_eq _ _
  rfl

variable [Code A] [Code X] {M : CostModel}

theorem pts_fill (d : X) : PTS M fun q : List X × Trace.Tape => fill d q.1 q.2 :=
  PTS.map₂ (F := fun (q : List X × Trace.Tape) p => (q.1.getD p.1 d,p.2))
    PTS.snd ((PTS.getD' PTS.fst.fst' PTS.snd.fst' d).pair PTS.snd.snd')

theorem pts_render (eq : PTS M same) (ok : PTS M check) (d : X) :
    PTS M (render same check d) := by
  have res := pts_lookup eq ok
  exact res.fst'.pair ((PTS.fst.snd'.pair res.snd').comp (pts_fill d))

theorem render_time (eq : PTS M same) (ok : PTS M check) (d : X) :
    ∃ τ, M.Runs (render same check d) τ ∧ PolyIn τ csize := (pts_render eq ok d).1

end HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program
