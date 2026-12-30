import MathProofs.HasseJump.OrientSpace

/-! # Charging orientation from the order matrix and unmarked instructions -/
namespace HasseJump.Clique.Slots.Syntax.Orientation
open HasseTreedepth Param
open Compiler (annotate pts_annotate)
variable {M : CostModel}

theorem poly_room (c d : ℕ) : PolyIn (room c d) id := by
  have n : PolyIn (fun n : ℕ => n) id := PolyIn.self
  have g : PolyIn growth id := ((n.mul n).add n).add (PolyIn.const 3)
  have stack : PolyIn stackLimit id := (PolyIn.const 1).add (n.mul g)
  have req : PolyIn argument id :=
    (n.add ((stack.add n).add (PolyIn.const 1))).add (PolyIn.const 1)
  have power : PolyIn (fun z : ℕ => c*(z+1)^d) id := ⟨c,d,fun _ => le_rfl⟩
  have block : PolyIn (blockLimit c d) id := PolyIn.comp (f := argument) power req
  exact (stack.add ((PolyIn.const 1).add (n.mul block))).add (PolyIn.const 1)

theorem pts_blocks {E : Type} [Code E] (block : E → Stack → Compiler.Node → Tape)
    (cost : PTS M fun q : E × Stack × Compiler.Node => block q.1 q.2.1 q.2.2) :
    PTS M fun q : E × List Compiler.Node => q.2.foldl (writeBlock block q.1) ([],[]) := by
  obtain ⟨c,d,lim⟩ := cost.2
  have roomPoly : PolyIn (fun q : E × List Compiler.Node => room c d (csize q)) csize :=
    PolyIn.comp (f := csize) (poly_room c d) PolyIn.self
  refine pts_foldl_gen (pts_writeBlock (block := block) cost) PTS.fst (PTS.const ([],[])) PTS.snd roomPoly ?_
  intro q i _
  have len : (q.2.take i).length ≤ csize q := by
    rw [List.length_take]
    exact (min_le_right _ _).trans ((length_le_csize _).trans (csize_snd_le q))
  obtain ⟨_,fs,out⟩ := blocks_size block lim q.1 (q.2.take i) (csize_fst_le q) len
    (fun _ h => (csize_le_of_mem (List.mem_of_mem_take h)).trans (csize_snd_le q))
  have bound := fs.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _)
  have written := out.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _)
  exact Nat.add_le_add_right (Nat.add_le_add bound written) 1

theorem pts_scan :
    PTS M fun q : Env × List Compiler.Node => q.2.foldl (step q.1) ([],[]) :=
  pts_blocks emit pts_emit

theorem pts_translate : PTS M translate := by
  have p : PTS M fun q : Data => q.1 := PTS.fst
  have k : PTS M fun q : Data => q.2.1 := PTS.snd.fst'
  have tape : PTS M fun q : Data => (annotate q.2.2).2 :=
    (PTS.snd.snd'.comp pts_annotate).snd'
  have scan := ((p.pair k).pair tape).comp pts_scan
  exact ((PTS.const 4).mul k).pair ((p.comp pts_N).pair scan.snd')

end HasseJump.Clique.Slots.Syntax.Orientation
