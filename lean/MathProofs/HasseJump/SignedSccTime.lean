import MathProofs.HasseJump.SignedSccCost
import MathProofs.HasseJump.SignedSccPacket
import MathProofs.HasseJump.SignedIntervalCost
import MathProofs.HasseJump.SignedIntervalFPT

/-! # Charging a complete batch on the order cut into strong components

The cut leaves the measure unchanged. Even a call that computes the
local replies and then discards them before decoding with the original
order fits the bound.
-/

namespace HasseJump.Clique.Active.Scc
open HasseTreedepth Param CountProgram
open Targets (Source extent)
open Slots.Syntax (Within)
open Interval (Request allowance)

variable {M : CostModel}

theorem pts_keep : PTS M fun q : Source × ℕ × ℕ => keep q.1 q.2.1 q.2.2 := by
  have x : PTS M fun q : Source × ℕ × ℕ => q.1 := PTS.fst
  have i : PTS M fun q : Source × ℕ × ℕ => q.2.1 := PTS.snd.fst'
  have j : PTS M fun q : Source × ℕ × ℕ => q.2.2 := PTS.snd.snd'
  have rows := (x.fst'.comp pts_posetCode).comp pts_rowsOf
  exact (pts_entry rows i j).and' (PTS.eq' ((x.pair i).comp pts_label) ((x.pair j).comp pts_label))

theorem pts_order : PTS M order := by
  have n : PTS M fun x : Source => x.1.code.N := (PTS.fst.comp pts_posetCode).comp pts_N
  have rows := Interval.pts_matrix (M := M) (f := keep) pts_keep
  refine (n.pair rows).recode fun x => ?_
  change enc (x.1.code.N,rowsOf (order x).code.lt) = enc (x.1.code.N,Interval.matrix x (keep x))
  have e : rowsOf (order x).code.lt = Interval.matrix x (keep x) :=
    rowsOf_eq_range _ (keep x) fun _ _ => rfl
  rw [e]

theorem pts_cut : PTS M cut := pts_order.pair PTS.snd

noncomputable def width (x : Source) := Interval.width (cut x)

noncomputable def cost (u : Request) := allowance (width u.1) + Biclique.measure u

private theorem copy_time (M : CostModel) : Within M cost (fun u => u) := by
  have d : PolyIn Biclique.measure cost := PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have a : PolyIn (fun u : Request => extent u.1) cost := d.mono fun _ => Nat.le_add_right _ _
  have b : PolyIn (fun u : Request => csize u.2) cost := d.mono fun _ => Nat.le_add_left _ _
  have input : PolyIn (fun u : Request => csize u) cost :=
    ((PolyIn.comp (f := Prod.fst) Targets.input_size a).add b).add (PolyIn.const 1)
  obtain ⟨t,r,h⟩ := (PTS.ident (M := M) (α := Request)).1
  exact ⟨⟨t,r,PolyIn.comp (f := id) h input⟩,input⟩

theorem deliver_cost (M : CostModel) : Within M cost deliver := by
  have start := copy_time M
  have localInput := start.post ((PTS.fst.comp pts_cut).pair PTS.snd)
  have budget : PolyIn (fun u : Request => Interval.cost (cut u.1,u.2)) cost := PolyIn.self
  have tpl := (localInput.comp (Interval.deliver_cost M) budget).post PTS.fst.snd'
  have original := start.post (PTS.fst.fst'.comp pts_posetCode)
  have both : PTS M fun q : Biclique.Packet × Biclique.Batch =>
      (q.1,Biclique.reply q.1 q.2) := PTS.fst.pair Biclique.pts_reply
  exact ((original.pair tpl).pair (start.post PTS.snd)).post both

noncomputable def byWidth : Parameterized where
  I := Request
  size := Biclique.measure
  param := fun u => width u.1

theorem deliver_time (M : CostModel) :
    ∃ (t : Request → ℕ) (C e : ℕ), M.Runs deliver t ∧ ∀ u,
      t u + csize (deliver u) ≤ C * ((allowance (width u.1)+1) *
        (Biclique.measure u+1))^e := by
  obtain ⟨⟨t,run,a⟩,b⟩ := deliver_cost M
  obtain ⟨C,e,le⟩ := a.add b
  refine ⟨t,C,e,run,fun u => (le u).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))⟩
  rw [cost,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
  omega

theorem deliver_fpt (M : CostModel) :
    ∃ t, M.Runs deliver t ∧ FPTBound byWidth (fun u => t u + csize (deliver u)) := by
  obtain ⟨t,C,e,run,bound⟩ := deliver_time M
  refine ⟨t,run,fun a => C*(allowance a+1)^e,e,fun u => ?_⟩
  simpa only [byWidth,mul_pow,Nat.mul_assoc] using bound u

end HasseJump.Clique.Active.Scc
