import MathProofs.HasseJump.AnnotationGatePacket

/-! # Constructing and using a single packet

The time proof for columns factors through a single root at the given
prefix. Both walks hold the packet fixed across all prefix calls.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates
open HasseTreedepth Param
open Binary (Word)
open Slots.Syntax.Shortcut (pts_matrix pts_acyclic)
open Extrema.Program (pts_top)

variable {M : CostModel}

theorem pts_prepare : PTS M prepare := by
  have q : PTS M fun x : Arg => x := PTS.ident
  have raw := q.snd'.snd'
  have routes := raw.comp Routes.pts_generate
  have m := PTS.length' routes.fst'
  have e : PTS M fun x : Arg => env x [] :=
    q.fst'.pair (q.snd'.fst'.pair (raw.fst'.snd'.pair
      (raw.fst'.fst'.pair ((m.add (PTS.const 1)).pair (PTS.const [])))))
  have layout := (e.comp pts_keys).pair (pts_square raw.fst'.snd')
  have code := (e.pair raw.snd').comp (PTS.map pts_emit)
  have prog := layout.pair (code.pair q.fst'.fst'.snd'.snd')
  have src := q.comp pts_source
  exact prog.pair (routes.pair ((src.comp pts_matrix).pair (src.comp pts_acyclic)))

theorem pts_width : PTS M width := PTS.length' PTS.snd.fst'.fst'

theorem pts_view : PTS M fun x : Packet × Word => view x.1 x.2 := by
  have q : PTS M fun x : Packet × Word => x.1 := PTS.fst
  have m := q.comp pts_width
  have c := q.fst'.fst'.pair ((m.add (PTS.const 1)).pair PTS.snd)
  have s := (c.pair q.fst'.snd'.fst').comp pts_run
  have root := PTS.getD' s.snd' (PTS.const 0) []
  exact m.pair (q.fst'.snd'.snd'.pair (PTS.snd.pair root))

theorem pts_read : PTS M fun x : View × ℕ => read x.1 x.2 := by
  have v : PTS M fun x : View × ℕ => x.1 := PTS.fst
  have ok := PTS.le' (PTS.length' v.snd'.snd'.fst') v.fst'
  refine pts_collect (test := fun (z : View × ℕ) (u : Key) =>
    decide (z.1.2.2.1.length ≤ z.1.1) && z.1.2.1.getD u.1 false && decide (u.2 = z.2))
      (v.fst'.add (PTS.const 1)) v.snd'.snd'.snd' ?_
  exact ((pts_up ok).and' (PTS.getD' (pts_up v.snd'.fst') PTS.snd.fst' false)).and'
    (PTS.eq' PTS.snd.snd' PTS.fst.snd')

theorem pts_columns : PTS M columns := by
  have v : PTS M fun x : Packet × Word × List ℕ => view x.1 x.2.1 :=
    (PTS.fst.pair PTS.snd.fst').comp pts_view
  exact (v.pair PTS.snd.snd').comp (PTS.map pts_read)

theorem pts_ask : PTS M fun x : Packet × ℕ × Word => ask x.1 x.2.1 x.2.2 :=
  (((PTS.fst.pair PTS.snd.snd').comp pts_view).pair PTS.snd.fst').comp pts_read

abbrev Walk := Packet × ℕ × Bool × Word
abbrev Request := Packet × ℕ × Word

theorem pts_index : PTS M fun x : Walk => index x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have m : PTS M fun x : Walk => width x.1 := PTS.fst.comp pts_width
  have call : PTS M fun x : Walk × Word => ask x.1.1 x.1.2.1 x.2 :=
    (PTS.fst.fst'.pair (PTS.fst.snd'.fst'.pair PTS.snd)).comp pts_ask
  unfold index
  refine BinaryIndex.pts_run (m := fun x : Walk => width x.1)
    (mode := fun x => x.2.2.1) (arg := fun x => x.2.2.2)
    (ask := fun x => ask x.1.1 x.1.2.1 x.2) m PTS.snd.snd'.fst' PTS.snd.snd'.snd' call ?_
  intro x w _
  exact (ask_length _ _ _).le

theorem pts_rank : PTS M rank := by
  have x : PTS M fun q : Request => q := PTS.ident
  have bits := (x.fst'.snd'.fst'.fst'.pair x.snd'.snd').comp Verifier.pts_scan
  exact ((x.fst'.pair (x.snd'.fst'.pair ((PTS.const false).pair bits))).comp pts_index).snd'

theorem pts_seek : PTS M seek := by
  have x : PTS M fun q : Request => q := PTS.ident
  have bits := ((x.fst'.pair (x.snd'.fst'.pair ((PTS.const true).pair x.snd'.snd'))).comp
    pts_index).fst'
  have addr := x.fst'.snd'.fst'.snd'
  have flags := PTS.map₂ (F := fun (q : Request) (i : ℕ) =>
      (index q.1 q.2.1 true q.2.2).1.getD i false) addr
      (PTS.getD' (pts_up bits) PTS.snd false)
  have p := x.fst'.snd'.snd'.fst'
  have z := (p.pair flags).comp Slots.Machine.pts_run
  exact z.pair ((p.pair z).comp Refinement.pts_finish)

theorem pts_maximum : PTS M maximum := by
  have n : PTS M fun p : Packet => p.2.2.1.N := PTS.snd.snd'.fst'.comp pts_N
  have js := PTS.range' (n.add (PTS.const 1))
  exact ((PTS.ident.pair ((PTS.const []).pair js)).comp pts_columns).comp pts_top

theorem pts_solve : PTS M solve := by
  have q : PTS M fun x : Packet × Word => x.1 := PTS.fst
  have best := q.comp pts_maximum
  have num := (q.pair (best.pair (PTS.const ([] : Word)))).comp pts_ask
  have le := ((num.pair PTS.snd).comp Binary.pts_scan).snd'.snd'
  have ok := q.snd'.snd'.snd'.and' le.not'
  have jumps := ((q.snd'.snd'.fst'.comp pts_N).sub (PTS.const 1)).sub best
  have out := (q.pair (best.pair PTS.snd)).comp pts_seek
  exact PTS.cond' ok ((PTS.const true).pair (jumps.pair out)) (PTS.const failure)

end HasseJump.Clique.Verifier.Sparse.Dense.Reader.Gates
