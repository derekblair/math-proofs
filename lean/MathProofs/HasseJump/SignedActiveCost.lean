import MathProofs.HasseJump.SignedRouteCost
import MathProofs.HasseJump.SlotSyntaxBounds

/-! # Charging a single compilation on the reduced order

The packet contains the original order and the retained name list.
The only width-dependent pass operates on the smaller instance.
-/

namespace HasseJump.Clique.Active
open HasseTreedepth Param CountProgram
open Slots.Syntax (Within)
open Targets (Source extent)
open Frontier.Transfer.Traversal (universeIndex width_factor)

abbrev Job := Source × Biclique.Batch

noncomputable def cost (u : Job) := Guarded.factor (reduce u.1).1 + Biclique.measure u

private theorem copy_time (M : CostModel) : Within M cost (fun u => u) := by
  have d : PolyIn Biclique.measure cost := PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have a : PolyIn (fun u : Job => extent u.1) cost := d.mono fun _ => Nat.le_add_right _ _
  have b : PolyIn (fun u : Job => csize u.2) cost := d.mono fun _ => Nat.le_add_left _ _
  have input : PolyIn (fun u : Job => csize u) cost :=
    ((PolyIn.comp (f := Prod.fst) Targets.input_size a).add b).add (PolyIn.const 1)
  obtain ⟨t,r,h⟩ := (PTS.ident (M := M) (α := Job)).1
  exact ⟨⟨t,r,PolyIn.comp (f := id) h input⟩,input⟩

private theorem pack_time (M : CostModel) :
    Within M (fun u : Job => Guarded.factor u.1.1 + Biclique.measure u)
      (fun u => (Biclique.pack u.1,u.2)) := by
  let s := fun u : Job => Guarded.factor u.1.1 + Biclique.measure u
  have head : PolyIn (fun u : Job => Guarded.factor u.1.1) s :=
    PolyIn.self.mono fun _ => Nat.le_add_right _ _
  have rest : PolyIn Biclique.measure s := PolyIn.self.mono fun _ => Nat.le_add_left _ _
  obtain ⟨t,C,e,run,le⟩ := Targets.post_time (M := M) (A := Biclique.Batch)
    (f := fun y : Biclique.Packet × Biclique.Batch => y) PTS.ident
  have poly : PolyIn (fun n : ℕ => C * (n+1)^e) id := ⟨C,e,fun _ => le_rfl⟩
  let mult := fun u : Job => Guarded.factor u.1.1 * (Biclique.measure u + 1)
  have lim := PolyIn.comp (f := mult) poly (head.mul (rest.add (PolyIn.const 1)))
  refine ⟨⟨t,run,lim.mono fun u => (le u).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _))⟩,?_⟩
  have q : PolyIn (fun u : Job =>
      Q (universeIndex (treewidth (HasseAdj u.1.1.code.rel)))) s :=
    head.mono fun u => (Nat.le_succ _).trans (width_factor _)
  exact PolyIn.comp (f := fun u : Job => u)
    (Targets.prepared_size (A := Biclique.Batch) M) (q.add rest)

theorem deliver_cost (M : CostModel) : Within M cost deliver := by
  have start := copy_time M
  have src := start.post (PTS.fst.comp pts_reduce)
  have batch := start.post PTS.snd
  have n := (src.post ((PTS.fst.comp pts_posetCode).comp pts_N)).2
  have small : PolyIn (fun u : Job => (reduce u.1).1.code.N) cost :=
    n.mono fun _ => by simp
  have head : PolyIn (fun u : Job => Guarded.factor (reduce u.1).1) cost :=
    PolyIn.self.mono fun _ => Nat.le_add_right _ _
  have measure := (small.add (src.post PTS.snd).2).add batch.2
  have packed := (src.pair batch).comp (pack_time M) (head.add measure)
  have fields := start.post (PTS.fst.comp ((PTS.fst.comp pts_posetCode).pair pts_retained))
  have org : PTS M fun y : (PosetCode × List ℕ) × Biclique.Packet × Biclique.Batch =>
      ((y.1.1,y.1.2,y.2.1),y.2.2) :=
    (PTS.fst.fst'.pair (PTS.fst.snd'.pair PTS.snd.fst')).pair PTS.snd.snd'
  have both : PTS M fun y : Packet × Biclique.Batch => (y.1,answer y.1 y.2) :=
    PTS.fst.pair pts_answer
  exact ((fields.pair packed).post org).post both

end HasseJump.Clique.Active
