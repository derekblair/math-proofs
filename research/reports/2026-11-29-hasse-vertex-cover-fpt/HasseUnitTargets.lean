import HassePairedRun
import HasseFlowComparison

/-! When no type repeats, the shifted children may be negative, but
cannot have active target greater than one. Every positive finish
then consists of a fixed prefix and closing the initial bank. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT Reg Arith Odometer CoMoMRecursiveEvaluator CoMoMActualStep
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

theorem BankReach.target_le {M w : ℕ} {seed : FrameInv (Fin M)} {a : ℤ}
    (root : ∀ d A l q v, seed d A l q v → ∀ i, q i ≤ a)
    {d A l q v} (reach : BankReach seed w d A l q v) : ∀ i, q i ≤ a := by
  induction reach with
  | root h => exact root _ _ _ _ _ h
  | zero _ _ ih => exact fun i => ih (.inl i)
  | scalar _ _ ih => exact fun i => ih (.inl i)
  | @cell r D m P s _ _ j _ _ _ ih =>
    intro i
    have hi := ih (.inl i)
    change P (.inl i) - (roundOffset M r j i : ℤ) ≤ a
    omega

theorem unitTarget (I : Input) (j t : ℕ) (rest : List ℕ) (out : List Bool)
    (small : ∀ a ∈ Loop.roundCensus I j, a ≤ 1) {r D m P s}
    (reach : BankReach (BankSeed I j t rest out) (width I - 1) (r+1) D m P s)
    (pos : 0 < P (active (Alphabet r))) : P (active (Alphabet r)) = 1 := by
  have upper : P (active (Alphabet r)) ≤ 1 := by
    refine BankReach.target_le ?_ reach _
    intro d A l q v start
    cases start
    intro i
    have row : Points.roundP I j i ∈ (Child.rows _ (Points.roundP I j)).reverse := by
      rw [← rows_number _ (Points.roundP I j) i]
      exact List.getElem_mem _
    rw [← census_rows, List.reverse_reverse] at row
    obtain ⟨x, hx, eq⟩ := List.mem_map.mp row
    rw [← eq]
    exact_mod_cast small x hx
  omega

private theorem unit_prefix {kernel close : Flow Reg} {s t : Store Reg} {c n : ℕ}
    (prepare : Runs prepareLevels s s c) (empty : s (work 36) = [])
    (run : RunsLE (finishLevels prepareLevels kernel close) s t n) :
    ∃ b, Runs close s t b ∧ Runs (finishLevels prepareLevels kernel close) s t (c+1+b) := by
  have skip : Runs (levelLoop kernel) s s 1 := by
    apply Runs.exit
    simp [unitTop, execute, empty] <;> rw [← empty, Function.update_eq_self]
  unfold finishLevels at run
  obtain ⟨v, ⟨_, _, first⟩, later⟩ := run.splitSeq
  have eq := first.same_end prepare
  subst v
  obtain ⟨u, ⟨_, _, test⟩, ⟨b, _, last⟩⟩ := later.splitSeq
  have he := test.same_end skip
  subst u
  exact ⟨b, last, (prepare.seq (skip.seq last)).congr rfl (Nat.add_assoc _ _ _).symm⟩

/-- Start after the scalar and shifted calls have filled the bank.
For a unit census only the closing code still needs timing here.
It includes the dot product, division and release. -/
theorem pairedFinish_unit (I : Input) (j : ℕ) (hj : j < Loop.rounds I)
    (hv : Loop.valid I j = true) (ho : Points.order I j ≠ List.nil)
    (small : ∀ a ∈ Loop.roundCensus I j, a ≤ 1) (t : ℕ) (ht : t ∈ Reader.retained I)
    (rest : List ℕ) (out : List Bool) {r D m P s}
    (reach : BankReach (BankSeed I j t rest out) (width I - 1) (r+1) D m P s)
    (pos : 0 < P (active (Alphabet r))) :
    let w := width I - 1
    let v := filled (scalarStore s m D P w) m (inactiveD D) (subTarget P) w
      ((HasseFixedCoreCount.bound (Points.order I j)+1)^r)
    let result := answerWord (down s w P) w (Exec.point (r+1) D m P).num
    ∃ b, Runs (closeLevel (.seq Dot.program (copyActive .b))) v result b ∧
      Runs SystemTables.pairedFinish v result (25*width I + 28 + b) := by
  intro w v result
  have hp := unitTarget I j t rest out small reach pos
  have layout := reach.layout (by
    intro d A k q u start
    cases start
    exact rootBankFrame I j t rest out)
  have free := reach.free (by
    intro d A k q u start
    cases start
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
  obtain ⟨_, _, _, left, done⟩ := free
  have shape := layout.afterScalar D
  have top : v (work 20) = enc (w+1) (↑(0+1 : ℕ)) ++ s (work 20) := by
    change enc (w+1) (P (active (Alphabet r))) ++ s (work 20) = _
    simp only [hp, Nat.zero_add, Nat.cast_one]
  have h36 : v (work 36) = [] := left
  have h37 : v (work 37) = [] := done
  have prep : Runs prepareLevels v v (prepareLevelTicks w 0) := by
    have a := prepareLevels_exact 0 _ top (by change (0 : ℤ) < 2^w; positivity) shape.call.width
      (shape.fill (inactiveD D) ((HasseFixedCoreCount.bound (Points.order I j)+1)^r)).cellScratch
      shape.call.scratch (congrFun shape.clean one).symm h36 h37
    refine a.congr ?_ rfl
    have e : Function.update v (work 36) [] = v := by rw [← h36, Function.update_eq_self]
    rw [unary_zero, e, ← h37, Function.update_eq_self]
  have plan := pairedRecords.tables.cells.operands.levels.plan I j hj hv ho t ht rest out r D m P s reach pos
  obtain ⟨b, last, run⟩ := unit_prefix (kernel := SystemTables.pairedCell)
    (close := closeLevel (.seq Dot.program (copyActive .b))) prep h36 plan.trace
  have lower : Points.interpWidth I.n ≤ width I := Reader.width_output _ _
  unfold Points.interpWidth at lower
  refine ⟨b, last, run.congr rfl ?_⟩
  unfold prepareLevelTicks countLevelTicks w
  simp only [Nat.zero_mul]
  omega

end HasseCounting.Stack.SampleSweep
