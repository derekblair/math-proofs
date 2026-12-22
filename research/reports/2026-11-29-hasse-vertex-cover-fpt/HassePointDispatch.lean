import HasseActiveCensus
import HasseEmptyTime

namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT Arith Odometer Reg
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

/-- Only nonempty rounds remain. The signed root target is already on stack 0. -/
structure NonemptySolver where
  solve : Flow Reg
  time : Input → ℕ
  point : ∀ I j, j < Loop.rounds I → Loop.valid I j = true → Points.order I j ≠ List.nil →
    ∀ t ∈ Reader.retained I, ∀ rest out,
    let v := bank (context I j) (width I) (Reader.retained I).length rest out
    RunsLE solve (v[point ↦ unary t][z ↦ enc (width I) t]
      [work 0 ↦ Child.packed (width I) _ (Points.roundP I j)])
      (v[z ↦ enc (width I) t][total ↦ enc (width I) (numerator I j t)]) (time I)
  multiplier : ℕ → ℕ
  prim : Nat.Primrec multiplier
  degree : ℕ
  bound : ∀ I k, hasCoverAtMost I k →
    time I ≤ multiplier k * ((encodeInput I).length+1)^degree

theorem pack_budget (I : Input) (w : ℕ) (hw : width I = w+1) :
    3*(I.n + types (Exec.core I).length)+3 +
      (I.n*(9*(w+1)+13) + types (Exec.core I).length*(9*w+23) + 1) ≤ emptyTime I := by
  have hh := Finset.card_le_univ (Exec.core I).toFinset
  rw [List.toFinset_card_of_nodup (core_nodup I), vertex_card] at hh
  have h : 8*(I.n+1)^3 ≤ width I := by
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.le_mul_of_pos_left _ (show 0 < Reader.scale (Exec.core I).length by
        unfold Reader.scale; omega)) _)
  have hn : I.n ≤ width I := by nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) (I.n+1)]
  have ht : types (Exec.core I).length ≤ width I := by
    refine le_trans (b := types I.n) (by unfold types; gcongr) ?_
    unfold types
    nlinarith
  let W := width I
  calc
    _ ≤ 3*(W+W)+3 + (W*(9*W+13) + W*(9*W+23) + 1) := by
      have : w+1 = W := hw.symm
      gcongr <;> omega
    _ ≤ 4096 * W^3 := by
      have h1 : 1 ≤ W := by unfold W; omega
      have h2 := Nat.pow_le_pow_right h1 (show 2 ≤ 3 by decide)
      have h3 : W ≤ W^3 := Nat.le_self_pow (by decide) _
      ring_nf
      omega

def dispatch (p : Flow Reg) := Flow.test (emptyCode core) emptySolve (.seq packCensus p)

theorem dispatch_runs (s : NonemptySolver) (I : Input) (j : ℕ)
    (hj : j < Loop.rounds I) (hv : Loop.valid I j = true) :
    Kernel (dispatch s.solve) (context I j) (width I) (Reader.retained I).length
      (Reader.retained I) (numerator I j) (emptyTime I + s.time I + 1) := by
  intro t ht rest out
  let v := bank (context I j) (width I) (Reader.retained I).length rest out
  have e := Layout.emptyCode_unary (A := core) (n := (Exec.core I).length)
    (s := v[point ↦ unary t][z ↦ enc (width I) t]) rfl
  rw [← show (Points.order I j).length = (Exec.core I).length from Points.pick_length I j] at e
  by_cases h : Points.order I j = List.nil
  · simp only [h,List.length_nil,decide_true] at e
    exact RunsLE.yes e ((emptyKernel I j h t ht rest out).mono (Nat.le_add_right _ _))
  · have hn : (Points.order I j).length ≠ 0 := by simpa using h
    rw [decide_eq_false hn] at e
    apply RunsLE.no e
    have hp : Points.interpWidth I.n ≤ width I := Reader.width_output _ _
    unfold Points.interpWidth at hp
    have hw : width I = width I - 1 + 1 := by omega
    have r := (packCensus_runs I j (width I - 1) (Reader.retained I).length t rest out).le
      (pack_budget I _ hw)
    rw [← hw] at r
    exact r.seq (s.point I j hj hv h t ht rest out)

noncomputable def NonemptySolver.complete (s : NonemptySolver) : Solver where
  solve := dispatch s.solve
  time := fun I => emptyTime I + s.time I + 1
  point := dispatch_runs s
  multiplier := fun k => emptyFactor k + s.multiplier k + 1
  prim := plus (plus emptyFactor_prim s.prim) (Nat.Primrec.const 1)
  degree := max 9 s.degree
  bound := by
    intro I k hk
    rw [Nat.add_mul,Nat.add_mul,one_mul]
    have pos : 0 < (encodeInput I).length + 1 := Nat.succ_pos _
    exact Nat.add_le_add (Nat.add_le_add
      ((emptyTime_bound I hk).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right pos (le_max_left _ _))))
      ((s.bound I k hk).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right pos (le_max_right _ _))))) (pow_pos pos _)

theorem headline_of_nonempty (s : NonemptySolver) : HasseCoverCountingFPT :=
  headline_of_solver s.complete

end HasseCounting.Stack.SampleSweep
