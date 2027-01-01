import MathProofs.HasseJump.BagOutput
import MathProofs.HasseJump.CountTraceCost
import MathProofs.HasseJump.AutomaticCost

/-! # Time to return a tree of bags, including all rejected guesses -/

namespace HasseJump.Frontier.Transfer.Traversal
open HasseTreedepth Param

theorem pts_bagWidth {M : CostModel} : PTS M BagTree.width := by
  have lengths : PTS M fun w : BagTree.Tape => w.map fun e => e.2.length :=
    PTS.map₂ (F := fun _ (e : Bool × List ℕ) => e.2.length) PTS.ident
      (PTS.length' PTS.snd.snd')
  exact (pts_maxList lengths).sub (PTS.const 1)

theorem pts_bagReport {M : CostModel} : PTS M fun y : WithSpace => bagReport y.val.1 := by
  have v : PTS M fun y : WithSpace => y.val := PTS.ident.recode fun _ => rfl
  have x : PTS M fun y : WithSpace => y.val.1.val := v.fst'.recode fun _ => rfl
  have p := x.fst'.comp pts_posetCode
  have l := pts_journal (p.comp pts_N) (p.comp pts_coverRows) x.snd'.fst' x.snd'.snd' v.snd'
    (fun y => y.property) (fun y => shape_cover y.val.1.val.1.code)
    (fun y => accepted_fits y.val.1)
  have tape := PTS.map₂ (F := fun _ => recordBag) l
    (PTS.snd.fst'.pair PTS.snd.snd'.snd'.fst')
  exact x.snd'.fst'.pair ((tape.comp pts_bagWidth).pair tape)

theorem bagReport_time (M : CostModel) :
    ∃ time, M.Runs bagReport time ∧
      PolyIn time (fun x => Q (universeIndex x.val.2.1) + csize x) := by
  have v : PTS M fun x : Input => x.val := PTS.ident.recode fun _ => rfl
  have d : PTS M fun x : Input => universeIndex x.val.2.1 :=
    (((PTS.const 5).mul (v.snd'.fst'.add (PTS.const 1))).add (PTS.const 1)).add (PTS.const 1)
  exact Frontier.unpadPower (f := bagReport) (d.add (PTS.const 4))
    (((PTS.const 2).mul d).add (PTS.const 4)) pts_bagReport

theorem decompose_time (M : CostModel) :
    ∃ (time : Poset → ℕ) (C e : ℕ), M.Runs decompose time ∧
      ∀ P, time P ≤ C * ((Q (universeIndex (treewidth (HasseAdj P.code.rel))) + 1) *
        (P.code.N + 1))^e :=
  product_time (accepted_poly (bagReport_time M) (P := fun P : Poset => P)
    (W := fun _ => []) (D := fun P => P.code.N) PTS.ident (PTS.const []) polyIn_csize_posets)

theorem fpt_decompose (M : CostModel) : FPTComputable M jumpProblem decompose := by
  obtain ⟨time,C,e,run,bound⟩ := decompose_time M
  refine ⟨time,run,fun t => C * (Q (universeIndex t) + 1)^e,e,fun P => ?_⟩
  simpa only [jumpProblem,mul_pow,Nat.mul_assoc] using bound P

end HasseJump.Frontier.Transfer.Traversal
