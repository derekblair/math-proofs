import MathProofs.HasseJump.AnnotationRouteTime
import MathProofs.HasseJump.AnnotationPreparedTime
import MathProofs.HasseJump.WeightedMatrix

/-! # A common numerical matrix interface

The packet is supplied. The other inputs are the column, named tape
with vertex count and colour list, matrix or index, and (for recovery)
the order. Neither operation takes an auxiliary lookup list.
-/

namespace HasseJump.Clique.Verifier.Routes
open HasseTreedepth Param
open Binary (Word)
open Sparse.Circuit (Packet index)

abbrev RankArg := ℕ × Input × Word
abbrev SeekArg := ℕ × Input × PosetCode × Word

def rank (q : Packet × RankArg) : Word :=
  let bits := scan (generate q.2.2.1).1 q.2.2.2
  (index q.1 q.2.1 false bits).2

def seek (q : Packet × SeekArg) : Word × List ℕ :=
  let bits := (index q.1 q.2.1 true q.2.2.2.2).1
  let p := q.2.2.2.1
  let square := Slots.Machine.run (p,project (generate q.2.2.1).2 bits)
  (square,Refinement.finish p square)

variable {M : CostModel}

theorem pts_rank : PTS M rank := by
  have masks : PTS M fun q : Packet × RankArg => (generate q.2.2.1).1 :=
    (PTS.snd.snd'.fst'.comp pts_generate).fst'
  have bits := (masks.pair PTS.snd.snd'.snd').comp pts_scan
  exact ((PTS.fst.pair (PTS.snd.fst'.pair ((PTS.const false).pair bits))).comp
    Sparse.Circuit.pts_index).snd'

theorem pts_seek : PTS M seek := by
  have x : PTS M fun q : Packet × SeekArg => q.2 := PTS.snd
  have bits := ((PTS.fst.pair (x.fst'.pair ((PTS.const true).pair x.snd'.snd'.snd'))).comp
    Sparse.Circuit.pts_index).fst'
  have addr := (x.snd'.fst'.comp pts_generate).snd'
  have flags := PTS.map₂ (F := fun (q : Packet × SeekArg) (i : ℕ) =>
      (index q.1 q.2.1 true q.2.2.2.2).1.getD i false) addr
      (PTS.getD' (pts_up bits) PTS.snd false)
  have p := x.snd'.snd'.fst'
  have square := (p.pair flags).comp Slots.Machine.pts_run
  exact square.pair ((p.pair square).comp Refinement.pts_finish)

theorem size_times (M : CostModel) :
    Sparse.Circuit.After M rank ∧ Sparse.Circuit.After M seek :=
  ⟨Sparse.Circuit.after_packet pts_rank,Sparse.Circuit.after_packet pts_seek⟩

theorem signed_times (M : CostModel) :
    Weighted.Ties.After M rank ∧ Weighted.Ties.After M seek :=
  ⟨Weighted.Ties.after_packet pts_rank,Weighted.Ties.after_packet pts_seek⟩

variable {k : ℕ} {p : Poset} {ks : List (Fin k)} {t : Term (Fin p.code.N) (Fin k)}
  {q : Packet} {j : ℕ} {i : Word} {S : Fin p.code.N → Fin p.code.N → Bool}

theorem rank_eq {n : ℕ} {u : Term (Fin n) (Fin k)} (ok : u.Valid)
    (full : ∀ x, x ∈ u.verts) (cs : List (Fin k)) (packet : Packet) (col : ℕ) (bits : Word) :
    rank (packet,col,input cs u,bits) =
      (index packet col false (answers cs u (Slots.Machine.relation n bits))).2 := by
  simp only [rank,generate_eq cs ok full,scan_eq]

theorem seek_eq (ok : t.Valid) (full : ∀ x, x ∈ t.verts)
    (good : Feasible (coversB p.code.rel) S)
    (word : (index q j true i).1 = answers ks t S) :
    let out := seek (q,j,input ks t,p.code,i)
    Slots.Machine.relation p.code.N out.1 = S ∧
      ∃ u ∈ exts p.code.rel Finset.univ, out.2 = u.map Fin.val ∧
        ∀ x y, S x y = true → selOf p.code.rel (posUnder u) x y = true := by
  have : IsStrictOrder _ p.code.rel := p.isPoset
  dsimp only [seek]
  simp only [generate_eq ks ok full,word,project_eq ks good (List.finRange p.code.N) full]
  exact ⟨Slots.Machine.run_flags p.code good,Slots.Machine.realize_flags p good⟩

end HasseJump.Clique.Verifier.Routes
