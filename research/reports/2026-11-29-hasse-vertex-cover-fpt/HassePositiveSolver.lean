import HasseZeroChain
import HasseSuspendedSolver

namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT CoMoMGenericMinors CoMoMRecursiveEvaluator Reg Arith Routines Grid Odometer
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

/-- Restore the counted root's leading word and include it in the dimension
before entering the same dispatcher used by scalar and cell calls. -/
def routed (positive : Flow Reg) : Flow Reg :=
  .seq (popWord pw tmp (work 20) (work 0) aux) <|
  .seq (put (work 11) true) <| .seq (childRoute positive) <|
  .seq (drop (work 11)) (popWord pw tmp (work 0) (work 20) aux)

def full (s : Store Reg) := s[work 11 ↦ true :: s (work 11)]

theorem routed_runs {r w n : ℕ} {s t : Store Reg} {positive : Flow Reg}
    (p : Alphabet (r+1) → ℤ) (hs : ActiveReady s w p) (ht : ActiveReady t w p)
    (run : RunsLE (childRoute positive) (full s) (full t) n) :
    RunsLE (routed positive) (suspended s w p) (suspended t w p) (n+8*w+8) := by
  have a := Child.resume (I := pw) (J := tmp) (A := work 20) (P := work 0) (T := aux)
    (by decide) w r p (s (work 20)) (s := suspended s w p) rfl rfl hs.width hs.temp hs.scratch
  have b := Child.suspend (I := pw) (J := tmp) (A := work 20) (P := work 0) (T := aux)
    (by decide) w r p ht.target ht.width ht.temp ht.scratch
  have d := drop_runs (work 11) (full t)
  simp only [full,Function.update_self,List.tail_cons,Function.update_idem,Function.update_eq_self] at d
  refine ((a.le le_rfl).seq ((((put_runs (work 11) true s).le le_rfl).seq
    (run.seq ((d.le le_rfl).seq (b.le le_rfl)))).congr ?_ rfl le_rfl)).mono (by omega)
  funext i
  by_cases hi : i = work 0
  · subst i; exact hs.target
  by_cases hj : i = work 20
  · subst i; rfl
  simp [suspended,hi,hj]

/-- The sample width covers all shifted targets, including overshoots. -/
theorem signedRange (I : Input) {w r : ℕ} (hw : width I = w+1)
    {p : Alphabet r → ℤ}
    (h : Child.Range (types (Exec.core I).length) (2*(Exec.core I).length+2) I.n r p) :
    ∀ i, -2^w ≤ p i ∧ p i < 2^w := by
  have hh := Finset.card_le_univ (Exec.core I).toFinset
  rw [List.toFinset_card_of_nodup (core_nodup I),vertex_card] at hh
  have big : 8*(I.n+1)^3 ≤ width I :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _
      (show 0 < Reader.scale (Exec.core I).length by unfold Reader.scale; omega)) _)
  have bound : (types (Exec.core I).length-r)*(2*(Exec.core I).length+2) ≤ w := by
    refine le_trans (Nat.mul_le_mul (Nat.sub_le _ _) le_rfl) ?_
    refine le_trans (b := types I.n * (2*I.n+2)) (by unfold types; gcongr) ?_
    unfold types
    nlinarith
  have hn : I.n ≤ w := by nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) (I.n+1)]
  have pow : (w : ℤ) < 2^w := by exact_mod_cast w.lt_two_pow_self
  intro i
  have hi := h i
  omega

theorem rootRange (I : Input) (j w : ℕ) (hw : width I = w+1) :
    ∀ i, -2^w ≤ Points.roundP I j i ∧ Points.roundP I j i < 2^w := by
  apply signedRange I hw
  intro i
  have h := census_mass (Exec.kind (Points.order I j))
  rw [vertex_card] at h
  have le : census (Exec.kind (Points.order I j)) i ≤ I.n := by
    rw [← h]
    exact Finset.single_le_sum (f := fun k => census (Exec.kind (Points.order I j)) k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  unfold Points.roundP
  exact ⟨le_trans (neg_nonpos.mpr (by positivity)) (by positivity),by exact_mod_cast le⟩

theorem routeBudget (I : Input) (j w B : ℕ) (hw : width I = w+1) :
    chainCost w B (types (Points.order I j).length) + 2 + 8*width I+8 ≤ emptyTime I + B := by
  rw [show (Points.order I j).length = (Exec.core I).length from Points.pick_length I j]
  have hh := Finset.card_le_univ (Exec.core I).toFinset
  rw [List.toFinset_card_of_nodup (core_nodup I),vertex_card] at hh
  have h : 8*(I.n+1)^3 ≤ width I :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _
      (show 0 < Reader.scale (Exec.core I).length by unfold Reader.scale; omega)) _)
  have ht : types (Exec.core I).length ≤ width I := by
    refine le_trans (b := types I.n) (by unfold types; gcongr) ?_
    unfold types
    nlinarith
  have h2 := Nat.pow_le_pow_right (show 1 ≤ width I by omega) (show 2 ≤ 3 by decide)
  have h3 : width I ≤ width I ^ 3 := Nat.le_self_pow (by decide) _
  have h4 := Nat.mul_le_mul ht (show 22*w+47 ≤ 22*width I+47 by omega)
  have h5 : width I * (22*width I+47) = 22*(width I)^2+47*width I := by ring
  rw [h5] at h4
  unfold chainCost emptyTime
  omega

structure PositiveSolver where
  solve : Flow Reg
  time : Input → ℕ
  point : ∀ I j, j < Loop.rounds I → Loop.valid I j = true → Points.order I j ≠ List.nil →
    ∀ t ∈ Reader.retained I, ∀ rest out,
    PositiveTrace solve (width I - 1) (time I) (fun _ => 1) (types (Points.order I j).length)
      (perturb (Points.roundD I j) (Points.roundB I j) t) (Points.roundP I j)
      (marked (full (countedRoot I j t rest out)))
  multiplier : ℕ → ℕ
  prim : Nat.Primrec multiplier
  degree : ℕ
  bound : ∀ I k, hasCoverAtMost I k →
    time I ≤ multiplier k * ((encodeInput I).length+1)^degree

noncomputable def PositiveSolver.complete (s : PositiveSolver) : SuspendedSolver where
  solve := routed s.solve
  time := fun I => emptyTime I + s.time I
  point := by
    intro I j hj hv ho t ht rest out
    let v := countedRoot I j t rest out
    let w := width I - 1
    have hi : Points.interpWidth I.n ≤ width I := Reader.width_output _ _
    unfold Points.interpWidth at hi
    have hw : width I = w+1 := by unfold w; omega
    have h := rootReady I j t rest out
    have ready : CallReady (full v) w (Points.roundP I j) := by
      refine ⟨?_,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
      · rw [← hw]; rfl
      · rw [rootDim,unary_succ]; rfl
      · rw [← hw]; rfl
    have call := childRoute_runs ready (rootRange I j w hw) (s.point I j hj hv ho t ht rest out)
    let u := v[total ↦ enc (width I) (numerator I j t)]
    have eq : answerWord (full v) w (numerator I j t) = full u := by
      unfold answerWord full u
      rw [← hw]
      funext i
      by_cases hi : i = total
      · subst i; rfl
      simp [Function.update_apply,hi]
    have run := routed_runs (rootTarget I j) h (t := u) ⟨h.target,h.width,h.temp,h.scratch⟩
      (call.congr rfl eq le_rfl)
    exact run.mono (routeBudget I j w (s.time I) hw)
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

theorem headline_of_positive (s : PositiveSolver) : HasseCoverCountingFPT :=
  headline_of_suspended s.complete

end HasseCounting.Stack.SampleSweep
