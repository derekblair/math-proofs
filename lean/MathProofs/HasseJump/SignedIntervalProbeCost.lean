import MathProofs.HasseJump.SignedIntervalCost
import MathProofs.HasseJump.SignedIntervalProbe
import MathProofs.HasseJump.SlotSyntaxBounds

/-! # Cost of selecting a presentation before compiling its template -/

namespace HasseJump.Clique.Active.Interval
open HasseTreedepth Param CountProgram
open Frontier.Transfer.Traversal
open Frontier (Padded unpad)
open Slots.Syntax (Within)
open Targets (Source)

theorem advance_time (M : CostModel) :
    ∃ t, M.Runs (fun q : Source × ℕ × ℕ => nextGuess (testEither q.1) q.2.1) t ∧
      PolyIn t (fun q => trialBudget q.2.1 + csize q) := by
  have k : PTS M fun q : Source × ℕ × ℕ => q.2.1+1 := PTS.snd.fst'.add (PTS.const 1)
  refine unpad (f := fun q : Source × ℕ × ℕ => nextGuess (testEither q.1) q.2.1) k ?_
  have v : PTS M fun q : Padded (fun a : Source × ℕ × ℕ => a.2.1+1) => q.val :=
    PTS.ident.recode fun _ => rfl
  have p := v.fst'.fst'.fst'.comp pts_posetCode
  have r := (v.fst'.fst'.comp pts_thin).comp pts_posetCode
  have t := v.fst'.snd'.fst'
  have a := Probe.pts_test (p.comp pts_N) (p.comp pts_coverRows) t v.snd' (fun q => q.property)
  have b := Probe.pts_test (r.comp pts_N) (r.comp pts_coverRows) t v.snd' (fun q => q.property)
  exact pts_switch (a.or' b) t (t.add (PTS.const 1))

def probeCost (x : Source) := trialBudget (first x) + first x + csize x

theorem stop_time (M : CostModel) : Within M probeCost stop := by
  have mono : Monotone trialBudget := by
    intro a b h
    unfold trialBudget
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨seek_time (ok := testEither) (stop := first)
    ((PTS.fst.comp pts_posetCode).comp pts_N) first_hit mono (advance_time M),?_⟩
  refine (PolyIn.self.add (PolyIn.const 1)).mono fun x => ?_
  rw [csize_nat,stop_eq]
  unfold probeCost
  omega

private theorem probe_time (M : CostModel) :
    Within M (fun q : Source × ℕ => trialBudget q.2 + csize q)
      (fun q => probeAt q.1.1 q.2) := by
  refine ⟨?_,(PolyIn.const 2).mono fun q => csize_bool_le (probeAt q.1.1 q.2)⟩
  have k : PTS M fun q : Source × ℕ => q.2+1 := PTS.snd.add (PTS.const 1)
  refine unpad (f := fun q : Source × ℕ => probeAt q.1.1 q.2) k ?_
  have v : PTS M fun q : Padded (fun a : Source × ℕ => a.2+1) => q.val :=
    PTS.ident.recode fun _ => rfl
  have p := v.fst'.fst'.fst'.comp pts_posetCode
  exact Probe.pts_test (p.comp pts_N) (p.comp pts_coverRows) v.fst'.snd' v.snd'
    (fun q => q.property)

theorem originalFirst_time (M : CostModel) : Within M probeCost originalFirst := by
  have start : Within M probeCost (fun x => x) :=
    Within.of_pts PTS.ident (fun _ => Nat.le_add_left _ _)
  have both := start.pair (stop_time M)
  have trial : PolyIn (fun x => trialBudget (stop x)) probeCost := by
    refine PolyIn.self.mono fun x => ?_
    rw [stop_eq]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  exact both.comp (probe_time M) (trial.add both.2)

end HasseJump.Clique.Active.Interval
