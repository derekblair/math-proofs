import HasseRootReturn

namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT Reg Arith Routines Odometer
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

theorem rootOverhead (I : Input) {t : ℕ} (ht : t ∈ Reader.retained I) :
    let h := (Exec.core I).length
    4*I.n + 9*types h + 3 + (8*width I + 6 + releaseTime (width I) h t) ≤ emptyTime I := by
  let l := (Exec.core I).length
  let m := Reader.scale l * (I.n+1)
  have hn : I.n+1 ≤ m := Nat.le_mul_of_pos_left _ (by unfold Reader.scale; omega)
  have hm : m ≤ width I := by
    change m ≤ 8*m^3
    exact (Nat.le_self_pow (by decide : 3 ≠ 0) m).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hg : t ≤ m := by
    obtain ⟨i,hi,_,rfl⟩ := Reader.mem_kept.mp ht
    rw [vertex_card] at hi
    refine Nat.le_trans hi ((Nat.le_succ _).trans ((Points.points_two_pow l I.n).trans
      (Nat.mul_le_mul_right _ ?_)))
    have e : Points.pointsExp l ≤ 2^4*(2*l+1)^2 := by unfold Points.pointsExp types; nlinarith
    have g : 2^Points.pointsExp l ≤ Reader.countFactor l := Nat.pow_le_pow_right (by decide) e
    unfold Reader.scale
    omega
  have hh := Finset.card_le_univ (Exec.core I).toFinset
  rw [List.toFinset_card_of_nodup (core_nodup I),vertex_card] at hh
  have h : 8*(I.n+1)^3 ≤ width I :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)
  have hr : types l ≤ width I := by
    refine le_trans (b := types I.n) (by unfold types l; gcongr) ?_
    unfold types
    nlinarith
  have h2 := Nat.pow_le_pow_right (show 1 ≤ width I by omega) (show 2 ≤ 3 by decide)
  have h3 : width I ≤ width I ^ 3 := Nat.le_self_pow (by decide) _
  have h4 := Nat.mul_le_mul_right (width I) hr
  rw [← pow_two] at h4
  dsimp only
  unfold releaseTime emptyTime
  unfold l at hr h4
  omega

structure SuspendedSolver where
  solve : Flow Reg
  time : Input → ℕ
  point : ∀ I j, j < Loop.rounds I → Loop.valid I j = true → Points.order I j ≠ List.nil →
    ∀ t ∈ Reader.retained I, ∀ rest out,
    let s := countedRoot I j t rest out
    RunsLE solve (suspended s (width I) (rootTarget I j))
      (suspended (s[total ↦ enc (width I) (numerator I j t)]) (width I) (rootTarget I j)) (time I)
  multiplier : ℕ → ℕ
  prim : Nat.Primrec multiplier
  degree : ℕ
  bound : ∀ I k, hasCoverAtMost I k →
    time I ≤ multiplier k * ((encodeInput I).length+1)^degree

noncomputable def SuspendedSolver.complete (s : SuspendedSolver) : SeededSolver where
  solve := .seq rootCount (.seq (withActive s.solve) releaseRoot)
  time := fun I => emptyTime I + s.time I
  point := by
    intro I j hj hv ho t ht rest out
    have h := rootReady I j t rest out
    have b := withActive_runs (rootTarget I j) h
      (t := (countedRoot I j t rest out)[total ↦ enc (width I) (numerator I j t)])
      ⟨h.target,h.width,h.temp,h.scratch⟩ (s.point I j hj hv ho t ht rest out)
    have budget := rootOverhead I ht
    exact ((rootCount_runs I j t rest out).le le_rfl |>.seq
      (b.seq ((release_runs I j t rest out (numerator I j t)).le le_rfl))).mono (by omega)
  multiplier := fun k => emptyFactor k + s.multiplier k
  prim := plus emptyFactor_prim s.prim
  degree := max 9 s.degree
  bound := by
    intro I k hk
    rw [Nat.add_mul]
    have pos : 0 < (encodeInput I).length + 1 := Nat.succ_pos _
    exact Nat.add_le_add
      ((emptyTime_bound I hk).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right pos (le_max_left _ _))))
      ((s.bound I k hk).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right pos (le_max_right _ _))))

theorem headline_of_suspended (s : SuspendedSolver) : HasseCoverCountingFPT :=
  headline_of_seeded s.complete

end HasseCounting.Stack.SampleSweep
