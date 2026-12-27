import HasseRecursiveClock

/-! A timeout in any charged local observation puts the entire sum
above the trial budget. Rejected offsets and untaken branches need
no observation. This lets a trial use a much smaller limit than the
a priori table production bound. -/
namespace HasseCounting.Stack.SampleSweep.Clock
open CoMoMRecursiveEvaluator CoMoMActualStep CoMoMContraction Odometer
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

/-- Durations are indistinguishable up to and including the cutoff. -/
def Agree (fuel x y : ℕ) : Prop := x = y ∨ (fuel < x ∧ fuel < y)

variable {fuel x y a b M r w limit : ℕ}

theorem Agree.same : Agree fuel x x := Or.inl rfl

theorem Agree.add (h : Agree fuel x y) (g : Agree fuel a b) :
    Agree fuel (x+a) (y+b) := by
  unfold Agree at *
  omega

theorem Agree.sum {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, Agree fuel (f i) (g i)) :
    Agree fuel (∑ i ∈ Finset.range n, f i) (∑ i ∈ Finset.range n, g i) := by
  induction n with
  | zero => simp only [Finset.range_zero,Finset.sum_empty]; exact Agree.same
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add (h n (by omega))

theorem Agree.cutoff (h : Agree fuel x y) :
    (if x ≤ fuel then some x else none) = if y ≤ fuel then some y else none := by
  rcases h with e | ⟨l,r⟩
  · rw [e]
  · rw [ite_eq_right (not_le.mpr l),ite_eq_right (not_le.mpr r)]

private theorem observe_agree {flow : Flow Reg} {s t : Store Reg}
    (run : RunsLE flow s t limit) (after : Store Reg → ℕ) :
    Agree fuel (FinishClock.observe flow fuel after s) (FinishClock.observe flow limit after s) := by
  obtain ⟨n,le,steps⟩ := run
  rw [FinishClock.observe_eq steps le after,FinishClock.observe,
    Replay.flowTrial_cutoff steps (FinishClock.snapshot_eq s)]
  by_cases ok : n ≤ fuel
  · rw [ite_eq_left ok]
    exact Agree.same
  · rw [ite_eq_right ok]
    change Agree fuel (fuel+1) (n+after t)
    exact Or.inr ⟨by omega,by omega⟩

private theorem levels_agree {W : ℕ} {f g : CellTicks M} (l left : ℕ)
    (h : ∀ i t, l ≤ i → i+t+1 = l+left → ∀ j < (M+1)^r,
      deg (roundOffset M r j) ≤ M → ∀ k, Agree fuel (f i t j k) (g i t j k)) :
    Agree fuel (levelTicks r W f l left) (levelTicks r W g l left) := by
  induction left generalizing l with
  | zero =>
    simp only [levelTicks]
    exact Agree.same
  | succ t ih =>
    have rest := ih (l+1) (fun i u hi hit => h i u (by omega) (by omega))
    simp only [levelTicks]
    refine ((Agree.add ?_ Agree.same).add rest).add Agree.same
    unfold bankTicks offsetTicks
    refine Agree.same.add ((Agree.add (Agree.sum ?_) Agree.same).add Agree.same)
    intro j hj
    refine (Agree.add ?_ Agree.same).add Agree.same
    unfold boundedTicks
    refine Agree.same.add (Agree.add ?_ Agree.same)
    by_cases ok : (tuple M r j).sum ≤ M
    · simp only [ite_eq_left ok,emitTicks]
      refine Agree.same.add ((Agree.sum ?_).add Agree.same)
      intro k hk
      simp only [SampleSweep.slotTicks,dite_eq_left hk]
      exact ((h l t le_rfl (by omega) j hj (by rwa [roundDegree]) ⟨k,hk⟩).add
        Agree.same).add Agree.same
    · simp only [ite_eq_right ok]
      exact Agree.same

/-- Only the accepted offsets on the actual levels affect the sum. -/
theorem levelTicks_congr {W : ℕ} {f g : CellTicks M} (l left : ℕ)
    (h : ∀ i t, l ≤ i → i+t+1 = l+left → ∀ j < (M+1)^r,
      deg (roundOffset M r j) ≤ M → ∀ k, f i t j k = g i t j k) :
    levelTicks r W f l left = levelTicks r W g l left := by
  have eq : Agree (levelTicks r W f l left) (levelTicks r W f l left) (levelTicks r W g l left) :=
    levels_agree l left fun i t hi hit j hj ok k => Or.inl (h i t hi hit j hj ok k)
  rcases eq with same | ⟨bad,_⟩
  · exact same
  · exact (lt_irrefl _ bad).elim

/-- Only a successor cell can exhaust the local observation limit. -/
theorem finish_agree {D : Fin M → Alphabet (r+1) → ℚ} {m : Fin M → ℕ}
    {p : Alphabet (r+1) → ℤ} {s : Store Reg} {l : ℕ}
    {coeff : Fin M → Alphabet r → ℤ} {zeta : Fin M → ℤ}
    {assemble : Flow Reg} {d : ℕ}
    (cells : SystemTables.Assembly assemble limit w l D m p s coeff zeta) :
    let v := scalarStore s m D p w
    let F := levelCell D m (subTarget p)
    Agree fuel (FinishClock.ticks assemble d fuel w l v F)
      (FinishClock.ticks assemble d limit w l v F) := by
  intro v F
  unfold FinishClock.ticks
  refine Agree.same.add (Agree.add (levels_agree 0 l ?_) Agree.same)
  intro i t _ hit j hj ok k
  rw [Nat.zero_add] at hit
  obtain ⟨_,_,_,_,_,_,run⟩ := cells i t hit j hj ok k
  exact observe_agree run (SystemTables.afterTables w i)

private theorem fill_agree {m : Fin M → ℕ} {f g : ℕ → Fin M → ℕ}
    (h : ∀ j < (M+1)^r, deg (roundOffset M r j) ≤ M →
      ∀ k, Agree fuel (f j k) (g j k)) :
    Agree fuel (fillTicks M r (blockTicks w r m f)) (fillTicks M r (blockTicks w r m g)) := by
  unfold fillTicks fillPrefix
  refine (Agree.same.add (Agree.sum ?_)).add Agree.same
  intro j hj
  refine Agree.same.add ?_
  by_cases ok : (tuple M r j).sum ≤ M
  · simp only [ite_eq_left ok,blockTicks]
    refine ((Agree.same.add ?_).add Agree.same).add Agree.same
    unfold slotTicks
    refine (Agree.same.add (Agree.sum ?_)).add Agree.same
    intro k hk
    simp only [dispatchTicks,dite_eq_left hk]
    exact (Agree.same.add (h j hj (by rwa [roundDegree]) ⟨k,hk⟩)).add Agree.same
  · simp only [ite_eq_right ok]
    exact Agree.same

variable {seed : FrameInv (Fin M)}

/-- The smaller limit is safe even when it times out partway through
a child. Only calls visited from the supplied root require a bound. -/
theorem visit_agree
    (close : ∀ r D m p s, BankReach seed w (r+1) D m p s → 0 < p (active (Alphabet r)) →
      Agree fuel (finishTicks w fuel D m p s) (finishTicks w limit D m p s))
    (d : ℕ) : ∀ D m p s, BankReach seed w d D m p s → ∀ root,
      Agree fuel (visit M w fuel d D m p s root) (visit M w limit d D m p s root) := by
  induction d with
  | zero =>
    intro D m p s _ root
    simp only [visit]
    exact Agree.same
  | succ r ih =>
    intro D m p s reach root
    simp only [visit]
    refine Agree.same.add ?_
    by_cases neg : p (active (Alphabet r)) < 0
    · simp only [ite_eq_left neg]
      exact Agree.same
    simp only [ite_eq_right neg]
    by_cases zero : p (active (Alphabet r)) = 0
    · simp only [ite_eq_left zero]
      exact ih _ _ _ _ (reach.zero zero) root
    have pos : 0 < p (active (Alphabet r)) := by omega
    simp only [ite_eq_right zero,positiveTicks]
    refine (Agree.same.add (Agree.add ?_ (Agree.add (fill_agree ?_)
      (close _ _ _ _ _ reach pos)))).add Agree.same
    · unfold childTicks
      exact (((ih _ _ _ _ (reach.scalar pos) false).add Agree.same).add Agree.same).add Agree.same
    · intro j hj ok k
      simp only [cellTicks,childTicks]
      exact (((ih _ _ _ _ (reach.cell pos j hj ok k) false).add Agree.same).add
        Agree.same).add Agree.same

end HasseCounting.Stack.SampleSweep.Clock
