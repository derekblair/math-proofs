import MathProofs.HasseJump.SignedIntervalBudget
import MathProofs.HasseJump.CliqueSignedCost
import MathProofs.HasseJump.BagDistrictRange

/-! # Charging preparation, the original decoder and all batch outputs -/

namespace HasseJump.Clique.Active.Interval
open HasseTreedepth Param CountProgram
open Slots.Syntax (Within)
open Targets (Source extent)
open Frontier.Transfer.Traversal (universeIndex width_factor)

abbrev Request := Source × Biclique.Batch

noncomputable def cost (u : Request) := allowance (width u.1) + Biclique.measure u

private theorem copy_time (M : CostModel) : Within M cost (fun u => u) := by
  have d : PolyIn Biclique.measure cost := PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have a : PolyIn (fun u : Request => extent u.1) cost := d.mono fun _ => Nat.le_add_right _ _
  have b : PolyIn (fun u : Request => csize u.2) cost := d.mono fun _ => Nat.le_add_left _ _
  have input : PolyIn (fun u : Request => csize u) cost :=
    ((PolyIn.comp (f := Prod.fst) Targets.input_size a).add b).add (PolyIn.const 1)
  obtain ⟨t,r,h⟩ := (PTS.ident (M := M) (α := Request)).1
  exact ⟨⟨t,r,PolyIn.comp (f := id) h input⟩,input⟩

private theorem compile_time (M : CostModel) :
    Within M (fun u : Request => Guarded.factor u.1.1 + Biclique.measure u)
      (fun u => (Biclique.pack u.1,u.2)) := by
  let s := fun u : Request => Guarded.factor u.1.1 + Biclique.measure u
  have head : PolyIn (fun u : Request => Guarded.factor u.1.1) s :=
    PolyIn.self.mono fun _ => Nat.le_add_right _ _
  have rest : PolyIn Biclique.measure s := PolyIn.self.mono fun _ => Nat.le_add_left _ _
  obtain ⟨t,C,e,run,le⟩ := Targets.post_time (M := M) (A := Biclique.Batch)
    (f := fun y : Biclique.Packet × Biclique.Batch => y) PTS.ident
  have poly : PolyIn (fun n : ℕ => C * (n+1)^e) id := ⟨C,e,fun _ => le_rfl⟩
  let mult := fun u : Request => Guarded.factor u.1.1 * (Biclique.measure u + 1)
  have lim := PolyIn.comp (f := mult) poly (head.mul (rest.add (PolyIn.const 1)))
  refine ⟨⟨t,run,lim.mono fun u => (le u).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _))⟩,?_⟩
  have q : PolyIn (fun u : Request =>
      Q (universeIndex (treewidth (HasseAdj u.1.1.code.rel)))) s :=
    head.mono fun u => (Nat.le_succ _).trans (width_factor _)
  exact PolyIn.comp (f := fun u : Request => u)
    (Targets.prepared_size (A := Biclique.Batch) M) (q.add rest)

private theorem chosen_time (M : CostModel) :
    Within M cost (fun u => chosen u.1) := by
  have start := (copy_time M).post PTS.fst
  have head : PolyIn (fun u : Request => allowance (width u.1)) cost :=
    PolyIn.self.mono fun _ => Nat.le_add_right _ _
  have probe := start.comp (originalFirst_time M)
    (((head.add head).add start.2).mono fun u => probe_le u.1)
  have pick : PTS M fun q : Bool × Source => bif q.1 then q.2 else mask q.2 :=
    PTS.cond' PTS.fst PTS.snd (PTS.snd.comp pts_mask)
  exact (probe.pair start).post pick

theorem deliver_cost (M : CostModel) : Within M cost deliver := by
  have start := copy_time M
  have src := chosen_time M
  have batch := start.post PTS.snd
  have n := (src.post ((PTS.fst.comp pts_posetCode).comp pts_N)).2
  have vertices : PolyIn (fun u : Request => (chosen u.1).1.code.N) cost :=
    n.mono fun _ => by simp
  have head : PolyIn (fun u : Request => allowance (width u.1)) cost :=
    PolyIn.self.mono fun _ => Nat.le_add_right _ _
  have limit : PolyIn (fun u : Request => Guarded.factor (chosen u.1).1) cost :=
    (Frontier.Exact.District.power_poly head 24).mono fun u => factor_le u.1
  have measure := (vertices.add (src.post PTS.snd).2).add batch.2
  have packed := (src.pair batch).comp (compile_time M) (limit.add measure)
  have order := start.post (PTS.fst.fst'.comp pts_posetCode)
  have restore : PTS M fun q : PosetCode × Biclique.Packet × Biclique.Batch =>
      ((q.1,q.2.1.2),q.2.2) := (PTS.fst.pair PTS.snd.fst'.snd').pair PTS.snd.snd'
  have both : PTS M fun y : Biclique.Packet × Biclique.Batch =>
      (y.1,Biclique.reply y.1 y.2) := PTS.fst.pair Biclique.pts_reply
  exact ((order.pair packed).post restore).post both

end HasseJump.Clique.Active.Interval
