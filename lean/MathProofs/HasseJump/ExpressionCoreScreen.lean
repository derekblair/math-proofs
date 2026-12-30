import MathProofs.HasseJump.ExpressionCoreReduction

/-! # Removing small, certified and affordable cases from discovery

All tests use the numbered order alone. In particular, the machine
never tests whether the guide exceeds the unknown minimum.
-/

namespace HasseJump.Clique.Search.Cores
open HasseTreedepth Param Slots.Syntax
open LocalSupports (ready quick initial allowed adaptive residual)
open Profiles (width quotient)
open Exterior (Tapes Orders Fast fast_input)
open Probe.Table (improved)

variable (d : Bool) (e : ℕ) (p : Poset)

def screen : Bool × Source :=
  (ready d p || (allowed d e (initial d p) || decide ((improved d p).1 ≤ 3)),
    bif ready d p then quick d p else adaptive d e p)

theorem screen_sound : Sound d (screen d e) := by
  intro q ok
  simp only [screen,Bool.or_eq_true,decide_eq_true_eq] at ok
  change LocalSupports.PresentsAt d q
    (bif ready d q then quick d q else adaptive d e q) (width d q)
  cases h : ready d q with
  | true => exact LocalSupports.quick_spec d q h
  | false =>
    have eq : (adaptive d e q).1 = width d q := by
      rcases ok with hit | pass | small
      · rw [h] at hit
        contradiction
      · exact (LocalSupports.exact_iff d e q).mpr (.inl pass)
      · exact LocalSupports.exact_of_three d e q small
    exact eq ▸ (LocalSupports.adaptive_spec d e q).2.2

theorem screen_fast (M : CostModel) : Fast M d (fun _ => True) (screen d e) := by
  have start := (fast_input M d (fun _ => True)).pair (Probe.Table.improved_time M d)
  have test : PTS M fun q : LocalSupports.Bundle =>
      ready d q.1 || (allowed d e q || decide (q.2.1 ≤ 3)) :=
    (PTS.fst.comp (LocalSupports.pts_ready d)).or'
      ((LocalSupports.pts_allowed d e).or' (PTS.le' PTS.snd.fst' (PTS.const 3)))
  have tape : PTS M fun q : Poset × Source =>
      bif ready d q.1 then quick d q.1 else q.2 :=
    PTS.cond' (PTS.fst.comp (LocalSupports.pts_ready d))
      (PTS.fst.comp (LocalSupports.pts_quick d)) PTS.snd
  exact (start.post test).pair (((fast_input M d (fun _ => True)).pair
    (LocalSupports.adaptive_time d e M)).post tape)

theorem screen_miss (miss : (screen d e p).1 = false) :
    ready d p = false ∧ allowed d e (initial d p) = false ∧ 3 < (improved d p).1 := by
  simpa only [screen,Bool.or_eq_false_iff,decide_eq_false_iff_not,not_le] using miss

/-- All the stated restrictions hold simultaneously. -/
theorem remaining (h : Reduced (screen d e) p) :
    Connected p ∧ (quotient p).code.N = p.code.N ∧
    Woods.eligible p = false ∧ Exterior.wins d p (Exterior.natural p) 3 = false ∧
    3 ≤ width d p ∧ 4 ≤ (improved d p).1 ∧
    (p.code.N+1)^e < 2^(p.code.N - (improved d p).1 * (improved d p).1) := by
  obtain ⟨m,big,four⟩ := screen_miss d e p h.2.2
  rw [ready,Saturated.Local.ready_eq] at m
  obtain ⟨earlier,interval⟩ := Bool.or_eq_false_iff.mp m
  obtain ⟨no,forest⟩ := Bool.or_eq_false_iff.mp earlier
  refine ⟨h.1,h.2.1,forest,interval,Two.lower 4 0 d p le_rfl no,four,?_⟩
  have strict : (p.code.N+1)^e < 2^(residual d p - (improved d p).1 * (improved d p).1) := by
    apply Nat.lt_of_not_ge
    intro le
    have yes := (LocalSupports.allowed_iff d e (initial d p)).mpr le
    rw [big] at yes
    contradiction
  exact lt_of_lt_of_le strict (Nat.pow_le_pow_right (by decide)
    (Nat.sub_le_sub_right (LocalSupports.residual_size d p) _))

theorem exact_iff (M : CostModel) :
    Tapes M d (fun _ => True) id ↔ Orders M d (Reduced (screen d e)) id :=
  (reduction (screen_sound d e) (screen_fast d e M)).trans Exterior.orders_iff.symm

end HasseJump.Clique.Search.Cores
