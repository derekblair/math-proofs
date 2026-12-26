import HasseLevelLoop
import HasseBankRoot

namespace HasseCounting.Stack.SampleSweep
open Reg Arith CoMoMRecursiveEvaluator CoMoMContraction CoMoMActualStep HasseVertexCoverFPT
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {M r w : ℕ} {D : Fin M → Alphabet (r+1) → ℚ} {m : Fin M → ℕ}
  {P : Alphabet (r+1) → ℤ}

theorem levelBits_zero (W : ℕ) (D : Fin M → Alphabet (r+1) → ℚ)
    (m : Fin M → ℕ) (N : Alphabet r → ℤ) :
    levelBits W (levelCell D m N 0) =
      cellWords W (bankValues (initialCell m (inactiveD D) N) (bankOrder M r ((M+1)^r))) := by
  unfold levelBits bankValues
  apply congrArg (cellWords W)
  apply List.flatMap_congr
  intro a ha
  apply congrArg List.ofFn
  funext k
  have ok := bankComplete.mp ha
  have eq : ⇑(CoMoMActualLoop.inactiveTarget N a) = fun i => N i - (a i : ℤ) := by
    funext i; simp
  simp only [levelCell,dite_eq_left ok,Exec.run,Exec.read_freeze,Exec.initial,initialCell,eq]

def finishLevels (prepare kernel close : Flow Reg) :=
  Flow.seq prepare (.seq (levelLoop kernel) close)

/-- The remaining local proof obligations for a positive active target.
Preparation sets the two counters, the cell code has no loop obligation,
and closing sees only the final bank. -/
structure LevelPlan (prepare kernel close : Flow Reg) (w : ℕ)
    (D : Fin M → Alphabet (r+1) → ℚ) (m : Fin M → ℕ) (P : Alphabet (r+1) → ℤ)
    (s : Store Reg) (n : ℕ) : Prop where
  stages : ∃ (v : Store Reg) (steps pre c post : ℕ),
    P (active (Alphabet r)) = ↑(steps+1) ∧
    pre + (steps * levelCost M r (w+1) c + 1 + post) ≤ n ∧
    SweepReady M r v ∧ EmitReady v M (w+1) ∧ v (work 26) = [] ∧
    RunsLE prepare
      (filled (scalarStore s m D P w) m (inactiveD D) (subTarget P) w ((M+1)^r))
      ((filled v m (inactiveD D) (subTarget P) w ((M+1)^r))[work 36 ↦ unary steps][work 37 ↦ []]) pre ∧
    let f := levelCell D m (subTarget P)
    (∀ i t, i+t+1 = steps → ∀ j < (M+1)^r, deg (roundOffset M r j) ≤ M → ∀ k : Fin M,
      let u := visitCell (atLevel v (w+1) f i t) (w+1) (f (i+1)) j k
      RunsLE kernel u (u[total ↦ enc (w+1) (f (i+1) (roundOffset M r j) k)]) c) ∧
    RunsLE close
      (atLevel v (w+1) f steps 0)
      (answerWord (down s w P) w
        (Exec.base D m steps (Exec.read (Exec.run D m (subTarget P)
          (Exec.point r (inactiveD D)) steps)) ⟨0,by simp [deg]⟩).num) post

theorem LevelPlan.trace {prepare kernel close : Flow Reg} {s : Store Reg} {n : ℕ}
    (plan : LevelPlan prepare kernel close w D m P s n) :
    RunsLE (finishLevels prepare kernel close)
      (filled (scalarStore s m D P w) m (inactiveD D) (subTarget P) w ((M+1)^r))
      (answerWord (down s w P) w (Exec.point (r+1) D m P).num) n := by
  obtain ⟨v,steps,pre,c,post,hp,budget,h,e,empty,start,solve,last⟩ := plan.stages
  have loop := levelLoop_runs (levelCell D m (subTarget P)) h e empty 0 steps
    (kernel := kernel) (cost := c) (fun i t _ ht => solve i t (by omega))
  rw [Nat.zero_add] at loop
  have init : atLevel v (w+1) (levelCell D m (subTarget P)) 0 steps =
      (filled v m (inactiveD D) (subTarget P) w ((M+1)^r))[work 36 ↦ unary steps][work 37 ↦ []] := by
    rw [atLevel,levelBits_zero,filled,unary_zero]
  rw [init] at loop
  have pos : 0 ≤ P (active (Alphabet r)) := by omega
  rw [Exec.point,if_pos pos,hp,Int.toNat_natCast]
  exact (start.seq (loop.seq last)).mono budget

theorem thenLoop_of_run {next : Bool → Flow Reg} {flow : Flow Reg}
    {s t : Store Reg} {n : ℕ}
    (h : RunsLE flow s t n) : ThenLoop next flow s t n := by
  refine ⟨t,n,0,le_rfl,h,?_⟩
  intro v b rest
  rw [Nat.zero_add]
  exact rest

theorem LevelPlan.run {prepare kernel close : Flow Reg} {s : Store Reg} {n : ℕ}
    (plan : LevelPlan prepare kernel close w D m P s n) :
    ThenLoop (bankHandlers (finishLevels prepare kernel close)) (finishLevels prepare kernel close)
      (filled (scalarStore s m D P w) m (inactiveD D) (subTarget P) w ((M+1)^r))
      (answerWord (down s w P) w (Exec.point (r+1) D m P).num) n :=
  thenLoop_of_run plan.trace

noncomputable def positiveOfLevels (prepare kernel close : Flow Reg) (time : Input → ℕ) (multiplier : ℕ → ℕ)
    (degree : ℕ) (prim : Nat.Primrec multiplier)
    (bound : ∀ I k, hasCoverAtMost I k →
      time I ≤ multiplier k * ((encodeInput I).length+1)^degree)
    (solve : ∀ I j, j < Loop.rounds I → Loop.valid I j = true → Points.order I j ≠ List.nil →
      ∀ t ∈ Reader.retained I, ∀ rest out,
      let M := HasseFixedCoreCount.bound (Points.order I j)
      let w := width I - 1
      ∃ cost : ℕ → ℕ, Monotone cost ∧ cost (types (Points.order I j).length)+3 ≤ time I ∧
        ∀ r D m P s, BankReach (BankSeed I j t rest out) w (r+1) D m P s →
          0 < P (CoMoMActualStep.active (Alphabet r)) →
          ∃ n, descentCost w (cost r) r + 4*w+8 +
              bankTime M (List.ofFn m).sum w (cost r) r n ≤ cost (r+1) ∧
            LevelPlan prepare kernel close w D m P s n) :
    PositiveSolver := by
  apply positiveOfBanks (finishLevels prepare kernel close) time multiplier degree prim bound
  intro I j hj hv ho t ht rest out
  obtain ⟨cost,mono,le,step⟩ := solve I j hj hv ho t ht rest out
  refine ⟨cost,mono,le,?_⟩
  intro r D m P s reach pos
  obtain ⟨n,hn,plan⟩ := step r D m P s reach pos
  exact ⟨n,hn,plan.run⟩

end HasseCounting.Stack.SampleSweep
