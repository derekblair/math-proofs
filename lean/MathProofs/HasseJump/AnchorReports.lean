import MathProofs.HasseJump.AnchorReplies
import MathProofs.HasseJump.AnchorArithmetic

/-! # Reducing each exact answer before collecting the list

Only the arithmetic instruction sees the full answer. Its time depends
on the number of bits, bounded by the cost of writing a permutation.
-/

namespace HasseJump.AnchorOrder.Batch
open HasseTreedepth Param Arithmetic Clique.Slots.Syntax

noncomputable def report (q : Tagged) : Report :=
  (q.1,fours.size q.2 / 2,countFour q.2 % modulus q.1)

noncomputable def reports (x : Batch) := (requests x).map report

theorem reports_eq (x : Batch) :
    reports x = (calls x).map fun q =>
      (q.1,q.2.val.1.code.N / 2,Modulator.countTarget q.2 % modulus q.1) := by
  simp only [reports,requests,calls,emit,List.map_map]
  rfl

theorem answer_bits (y : Four) :
    (countFour y).size ≤ fours.size y * fours.size y + 1 := by
  have h : countFour y ≤ y.val.val.1.code.count :=
    Finset.card_le_card (fun _ hw => (mem_minJumpExts.mp hw).1)
  exact (Nat.size_le_size h).trans y.val.val.1.code.size_count_le

theorem target_le (q : Tagged) : fours.size q.2 ≤ csize q :=
  q.2.val.val.1.code.N_le_csize.trans
    ((csize_fst_le q.2.val.val).trans (csize_snd_le q))

theorem report_size : SizePoly report := by
  refine (((PolyIn.self.add PolyIn.self).add PolyIn.self).add (PolyIn.const 6)).mono fun q => ?_
  have h := csize_fst_le q
  rw [csize_nat] at h
  have small := Nat.mod_lt (countFour q.2) (show 0 < modulus q.1 from Nat.succ_pos _)
  have n := target_le q
  simp only [report,csize_prod,csize_nat]
  unfold modulus at *
  omega

private theorem op_time :
    PolyIn (fun q : Tagged => Op.cost (countFour q.2) (modulus q.1)) csize := by
  have n : PolyIn (fun q : Tagged => fours.size q.2) csize := PolyIn.self.mono target_le
  have a : PolyIn (fun q : Tagged => (countFour q.2).size) csize :=
    ((n.mul n).add (PolyIn.const 1)).mono fun q => answer_bits q.2
  have p : PolyIn (fun q : Tagged => (modulus q.1).size) csize := by
    refine PolyIn.self.mono fun q => ?_
    have le := csize_fst_le q
    rw [csize_nat] at le
    have h : (modulus q.1).size ≤ modulus q.1 := Nat.size_le.mpr Nat.lt_two_pow_self
    unfold modulus at *
    omega
  have width := (a.add p).add (PolyIn.const 1)
  exact (width.mul width).mono fun _ => (pow_two _).le

/-- The question is retained by the caller. The oracle supplies only
the second component, a natural leaf. -/
noncomputable def answered (q : Tagged) := (q,countFour q.2)

def reduceLine (z : Tagged × ℕ) : Report :=
  (z.1.1,fours.size z.1.2 / 2,z.2 % modulus z.1.1)

theorem reduceLine_time {M : CostModel} :
    ∃ u, M.Runs reduceLine u ∧ PolyIn (fun q => u (answered q)) csize := by
  have raw : PTS M fun q : Tagged => q.2.val.val := PTS.snd.recode fun _ => rfl
  have half : PTS M fun q : Tagged => fours.size q.2 / 2 :=
    ((raw.fst'.comp pts_posetCode).comp pts_N).div (PTS.const 2)
  have tag : PTS M fun q : Tagged => q.1 := PTS.fst
  have p : PTS M fun q : Tagged => modulus q.1 :=
    (tag.sub (PTS.const 1)).add (PTS.const 1)
  obtain ⟨a,ha,pa⟩ := tag.1
  obtain ⟨b,hb,pb⟩ := half.1
  obtain ⟨c,hc,pc⟩ := p.1
  obtain ⟨d,read⟩ := M.fst (α := Tagged) (β := ℕ)
  obtain ⟨e,leaf⟩ := M.snd (α := Tagged) (β := ℕ)
  have reduce := M.comp (M.pair leaf (M.comp read hc)) (M.arith .mod)
  refine ⟨_,M.pair (M.comp read ha) (M.pair (M.comp read hb) reduce),?_⟩
  have fixed : PolyIn (fun _ : Tagged => d) csize := PolyIn.const _
  exact (fixed.add pa).add ((fixed.add pb).add
    (((PolyIn.const e).add (fixed.add pc)).add op_time))

private theorem report_step {M : CostModel} {t : Four → ℕ} (h : M.Runs countFour t) :
    ∃ u, PolyIn u csize ∧ M.Runs report (fun q => u q + t q.2) := by
  obtain ⟨a,keep⟩ := M.ident (α := Tagged)
  obtain ⟨b,target⟩ := M.snd (α := ℕ) (β := Four)
  obtain ⟨v,reduce,pv⟩ := reduceLine_time (M := M)
  have prepare := M.pair keep (M.comp target h)
  have execute := M.comp prepare reduce
  refine ⟨_,(PolyIn.const (a+b)).add pv,M.mono execute ?_⟩
  intro q
  change a + (b + t q.2) + v (answered q) ≤ a+b+v (answered q) + t q.2
  omega

theorem report_list_size : SizePoly (List.map report) := by
  have a : SizePoly fun q : Unit × Tagged => report q.2 := SizePoly.snd.comp report_size
  exact ((SizePoly.const ()).pair SizePoly.ident).comp a.map

theorem reports_time {M : CostModel} (h : FPTComputable M fours countFour) :
    ∃ f, Within M (allowance f) reports := by
  obtain ⟨t,run,f,e,bound⟩ := h
  obtain ⟨u,pu,step⟩ := report_step run
  refine ⟨f,gather (t := t) (u := u) (e := e) step pu bound,?_⟩
  have base : PolyIn csize (allowance f) := PolyIn.self.mono fun _ => Nat.le_add_right _ _
  exact PolyIn.comp (f := requests) report_list_size
    (PolyIn.comp (f := id) (pts_requests (M := M)).2 base)

end HasseJump.AnchorOrder.Batch
