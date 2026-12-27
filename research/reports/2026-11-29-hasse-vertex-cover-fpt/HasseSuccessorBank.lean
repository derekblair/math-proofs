import HasseSuccessorBlock

namespace HasseCounting.Stack.SampleSweep
open Reg Arith Odometer Routines CoMoMRecursiveEvaluator CoMoMContraction CoMoMSquareSystem
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {M W r c : ℕ} {kernel : Flow Reg} {s : Store Reg}

def nextPrefix (s : Store Reg) (W : ℕ) (f : (Alphabet r → ℕ) → Fin M → ℤ) (j : ℕ) :=
  s[work 26 ↦ cellWords W (bankValues f (bankOrder M r j)) ++ s (work 26)]

/-- A kernel gets the offset digits on 3 and the slot on 34. The old
table stays available throughout the sweep. -/
theorem emitBank_exact {ticks : ℕ → Fin M → ℕ} (f : (Alphabet r → ℕ) → Fin M → ℤ)
    (h : SweepReady M r s) (e : EmitReady s M W)
    (solve : ∀ j < (M+1)^r, deg (roundOffset M r j) ≤ M → ∀ k : Fin M,
      let v := visiting (nextPrefix s W f j) (tuple M r j)
      let u := (pendingBlock v W (f (roundOffset M r j)) (k.val+1))[work 34 ↦ unary k.val]
      Runs kernel u (u[total ↦ enc W (f (roundOffset M r j) k)]) (ticks j k)) :
    Runs (bankSweep (emitBlock kernel)) s (nextPrefix s W f ((M+1)^r))
      (bankTicks M r (fun j => emitTicks W (ticks j))) := by
  have first : nextPrefix s W f 0 = s := by simp [nextPrefix,bankOrder,bankValues,cellWords]
  have ready (j : ℕ) : SweepReady M r (nextPrefix s W f j) := by
    refine ⟨h.empty,h.bound,h.count,?_⟩
    intro i lo hi
    have ne : i ≠ 26 := by omega
    simp [nextPrefix,ne,h.scratch i lo hi]
  have run := bankSweep_exact (M := M) (r := r) (p := emitBlock kernel) (c := fun j => emitTicks W (ticks j))
    (nextPrefix s W f) (fun j _ => ready j) ?_ ?_
  · rw [first] at run
    exact run
  · intro j hj ok
    have hr : EmitReady (visiting (nextPrefix s W f j) (tuple M r j)) M W :=
      ⟨e.slots,e.counter,e.spare,e.width,e.temp,e.scratch,e.result⟩
    refine (emitBlock_exact (ticks := ticks j) _ hr (solve j hj ok)).congr ?_ rfl
    funext x
    by_cases hx : x = work 26
    · subst x
      simp [pendingBlock,visiting,nextPrefix,cellWords,bankOrder,ok,bankValues]
    simp [pendingBlock,visiting,nextPrefix,Function.update_apply,hx]
  · intro j _ bad
    simp [nextPrefix,bankOrder,bad]

theorem emitBank_runs (f : (Alphabet r → ℕ) → Fin M → ℤ)
    (h : SweepReady M r s) (e : EmitReady s M W)
    (solve : ∀ j < (M+1)^r, deg (roundOffset M r j) ≤ M → ∀ k : Fin M,
      let v := visiting (nextPrefix s W f j) (tuple M r j)
      let u := (pendingBlock v W (f (roundOffset M r j)) (k.val+1))[work 34 ↦ unary k.val]
      RunsLE kernel u (u[total ↦ enc W (f (roundOffset M r j) k)]) c) :
    RunsLE (bankSweep (emitBlock kernel)) s (nextPrefix s W f ((M+1)^r))
      (sweepTime M r (emitCost M W c)) := by
  classical
  simp only [RunsLE] at solve
  choose! ticks le run using solve
  exact (emitBank_exact (ticks := ticks) f h e run).le
    (bankTicks_le fun j hj ok => emitTicks_le W (le j hj ok))

noncomputable def levelCell (D : Fin M → Alphabet (r+1) → ℚ) (m : Fin M → ℕ)
    (p : Alphabet r → ℤ) (level : ℕ) (a : Alphabet r → ℕ) (k : Fin M) : ℤ :=
  if h : deg a ≤ M then
    (Exec.read (Exec.run D m p (Exec.point r (CoMoMActualStep.inactiveD D)) level)
      (k,⟨a,by simpa using h⟩)).num
  else 0

theorem levelCell_succ (D : Fin M → Alphabet (r+1) → ℚ) (m : Fin M → ℕ)
    (p : Alphabet r → ℤ) (level : ℕ) (u : Unknown (Alphabet r) (Fin M)) :
    levelCell D m p (level+1) u.2.val u.1 =
      (Exec.read (Exec.advance D m p level
        (Exec.run D m p (Exec.point r (CoMoMActualStep.inactiveD D)) level)) u).num := by
  have ha : deg u.2.val ≤ M := by simpa using u.2.property
  unfold levelCell
  rw [dite_eq_left ha]
  rfl

theorem successorBank_runs (D : Fin M → Alphabet (r+1) → ℚ) (m : Fin M → ℕ)
    (p : Alphabet r → ℤ) (level : ℕ) (h : SweepReady M r s) (e : EmitReady s M W)
    (solve : ∀ j < (M+1)^r, ∀ ok : deg (roundOffset M r j) ≤ M, ∀ k : Fin M,
      let f := levelCell D m p (level+1)
      let v := visiting (nextPrefix s W f j) (tuple M r j)
      let u := (pendingBlock v W (f (roundOffset M r j)) (k.val+1))[work 34 ↦ unary k.val]
      let entry : Unknown (Alphabet r) (Fin M) := (k,⟨roundOffset M r j,by simpa using ok⟩)
      let old := Exec.run D m p (Exec.point r (CoMoMActualStep.inactiveD D)) level
      RunsLE kernel u (u[total ↦ enc W (Exec.read (Exec.advance D m p level old) entry).num]) c) :
    RunsLE (bankSweep (emitBlock kernel)) s (nextPrefix s W (levelCell D m p (level+1)) ((M+1)^r))
      (sweepTime M r (emitCost M W c)) := by
  apply emitBank_runs _ h e
  intro j hj ok k
  have run := solve j hj ok k
  dsimp only at run
  rw [← levelCell_succ] at run
  exact run

end HasseCounting.Stack.SampleSweep
