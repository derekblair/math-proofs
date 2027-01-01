import HasseProperClock

/-! The quartic exponent is sharp for the two named implementations.
The lower bound already holds on one edge with arbitrarily many
isolated labels. It places no restriction on other counting algorithms. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

/-- One comparison and m+1 isolated labels. -/
def oneEdge (m : ℕ) : Input where
  n := m+3
  ltTable i j := decide (i.val = 0 ∧ j.val = 1)
  irrefl i := by simp only [decide_eq_false_iff_not]; omega
  trans := by
    intro i j k hij hjk
    simp only [decide_eq_true_eq] at hij hjk
    omega

theorem oneEdge_cover (m : ℕ) : hasCoverAtMost (oneEdge m) 1 ∧
    ¬ hasCoverAtMost (oneEdge m) 0 := by
  let x : Fin (oneEdge m).n := ⟨0, by change 0 < m+3; omega⟩
  let y : Fin (oneEdge m).n := ⟨1, by change 1 < m+3; omega⟩
  have edge (i j : Fin (oneEdge m).n) :
      (oneEdge m).ltTable i j = true ↔ i.val = 0 ∧ j.val = 1 := by
    change decide (i.val = 0 ∧ j.val = 1) = true ↔ _
    rw [decide_eq_true_eq]
  have hit : hasse (oneEdge m) x y := by
    refine ⟨(edge x y).mpr ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨v, xv, vy⟩
    have h1 := ((edge x v).mp xv).2
    have h0 := ((edge v y).mp vy).1
    omega
  constructor
  · refine ⟨{x}, ?_, by simp⟩
    intro i j h
    exact Or.inl (Finset.mem_singleton.mpr (Fin.ext ((edge i j).mp h.1).1))
  · rintro ⟨H, cover, bound⟩
    have empty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero bound)
    have meet := cover x y hit
    simp [empty] at meet

/-- Every member of the family forces the adaptive machine to take the
same interpolation path as the original machine. -/
theorem oneEdge_proper (m : ℕ) : 0 < (Exec.core (oneEdge m)).length ∧
    (Exec.core (oneEdge m)).length < (oneEdge m).n := by
  obtain ⟨one, nz⟩ := oneEdge_cover m
  refine ⟨Nat.pos_of_ne_zero (fun e => nz ((emptyCore_iff _).mp e)), ?_⟩
  rw [(Exec.core_perm _).length_eq, Finset.length_toList]
  exact (chosen_le one).trans_lt (show 2*1 < m+3 by omega)

/-- Convert the per-call floor to the size convention of the target.
Even the empty input has one bit and the order set is never empty. -/
theorem visits_quartic (I : Input) :
    ((encodeInput I).length+1)^4 ≤ (Exec.candidates I).card * callFloor I := by
  have len : 1 ≤ (encodeInput I).length := by rw [input_length]; omega
  have scale : 0 < Reader.scale (Exec.core I).length := by unfold Reader.scale; omega
  calc
    _ ≤ (2 * (encodeInput I).length)^4 := Nat.pow_le_pow_left (by omega) _
    _ ≤ callFloor I := by
      rw [mul_pow, callFloor]
      exact Nat.mul_le_mul_right _ ((show 2^4 ≤ (256 : ℕ) by decide).trans
        (Nat.le_mul_of_pos_right _ (pow_pos scale 6)))
    _ ≤ _ := Nat.le_mul_of_pos_left _ (Loop.visits_pos I)

/-- The exact input/output maps from the target for a *fixed* machine. -/
def CountsBy (M : Turing.TM2ComputableAux Bool Bool) (I : Input) (b : ℕ) : Prop :=
  Nonempty (Turing.TM2OutputsInTime M.tm ((encodeInput I).map M.inputAlphabet.symm)
    (some ((encodeCount (count I)).map M.outputAlphabet.symm)) b)

def MachineTime (M : Turing.TM2ComputableAux Bool Bool) (d : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Nat.Primrec f ∧ ∀ I k, hasCoverAtMost I k →
    CountsBy M I (f k * ((encodeInput I).length+1)^d)

theorem oneEdge_lower (m b : ℕ)
    (run : CountsBy pairedMachine (oneEdge m) b ∨ CountsBy adaptiveMachine (oneEdge m) b) :
    ((encodeInput (oneEdge m)).length+1)^4 < b := by
  let I := oneEdge m
  obtain ⟨pos, lt⟩ := oneEdge_proper m
  obtain ⟨t, lo, left, right, _⟩ := proper_machines I pos lt
  refine ((visits_quartic I).trans_lt lo).trans_le ?_
  unfold CountsBy at run
  rcases run with run | run
  · have input : (encodeInput I).map pairedMachine.inputAlphabet.symm = encodeInput I := List.map_id _
    have output : (encodeCount (count I)).map pairedMachine.outputAlphabet.symm =
        encodeCount (count I) := List.map_id _
    rw [input, output] at run
    exact ((left b _).mp run).1
  · have input : (encodeInput I).map adaptiveMachine.inputAlphabet.symm = encodeInput I := List.map_id _
    have output : (encodeCount (count I)).map adaptiveMachine.outputAlphabet.symm =
        encodeCount (count I) := List.map_id _
    rw [input, output] at run
    exact (Nat.le_add_right _ _).trans ((right b _).mp run).1

/-- To defeat a proposed multiplier at k=1, use that very value as m.
This direction needs no recursiveness assumption on the multiplier. -/
theorem degree_lower {d : ℕ} (f : ℕ → ℕ)
    (runs : ∀ m,
      let I := oneEdge m
      let b := f 1 * ((encodeInput I).length+1)^d
      CountsBy pairedMachine I b ∨ CountsBy adaptiveMachine I b) : 4 ≤ d := by
  by_contra! small
  let I := oneEdge (f 1)
  let N := (encodeInput I).length+1
  have pos : 0 < N := Nat.succ_pos _
  have large : f 1 ≤ N := by
    unfold N
    rw [input_length]
    have size : I.n = f 1 + 3 := rfl
    omega
  have upper : f 1 * N^d ≤ N^4 := by
    calc
      _ ≤ N * N^3 := Nat.mul_le_mul large (Nat.pow_le_pow_right pos (by omega))
      _ = _ := by ring
  exact (not_lt_of_ge upper) (oneEdge_lower (f 1) _ (runs (f 1)))

theorem MachineTime.mono {M : Turing.TM2ComputableAux Bool Bool} {d e : ℕ}
    (h : MachineTime M d) (le : d ≤ e) : MachineTime M e := by
  obtain ⟨f, prim, run⟩ := h
  refine ⟨f, prim, ?_⟩
  intro I k hk
  obtain ⟨⟨out, bound⟩⟩ := run I k hk
  exact ⟨⟨out, bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) le))⟩⟩

theorem paired_degree (d : ℕ) : MachineTime pairedMachine d ↔ 4 ≤ d := by
  constructor
  · rintro ⟨f, _, run⟩
    exact degree_lower f fun m => Or.inl (run _ 1 (oneEdge_cover m).1)
  · intro le
    refine MachineTime.mono (d := 4) ?_ le
    refine ⟨fun k => pairedFactor k * 2, HasseCounting.times pairedFactor_prim (Nat.Primrec.const 2), ?_⟩
    intro I k hk
    obtain ⟨_, tr, bound⟩ := pairedTrace_bounds I
    unfold CountsBy
    have input : (encodeInput I).map pairedMachine.inputAlphabet.symm = encodeInput I := List.map_id _
    have output : (encodeCount (count I)).map pairedMachine.outputAlphabet.symm =
        encodeCount (count I) := List.map_id _
    rw [input, output]
    exact Trace.outputs (e := controllerEntry pairedInterpolation) (p := pairedBody.body)
      tr (bound k hk).2.2

theorem adaptive_degree (d : ℕ) : MachineTime adaptiveMachine d ↔ 4 ≤ d := by
  constructor
  · rintro ⟨f, _, run⟩
    exact degree_lower f fun m => Or.inr (run _ 1 (oneEdge_cover m).1)
  · intro le
    refine MachineTime.mono (d := 4) ?_ le
    refine ⟨fun k => adaptiveFactor k * 2, HasseCounting.times adaptiveFactor_prim (Nat.Primrec.const 2), ?_⟩
    intro I k hk
    obtain ⟨_, tr, bound⟩ := adaptiveTrace I
    unfold CountsBy
    have input : (encodeInput I).map adaptiveMachine.inputAlphabet.symm = encodeInput I := List.map_id _
    have output : (encodeCount (count I)).map adaptiveMachine.outputAlphabet.symm =
        encodeCount (count I) := List.map_id _
    rw [input, output]
    exact Trace.outputs (e := controllerEntry adaptiveInterpolation) (p := adaptiveBody.body)
      tr (bound.trans (adaptiveBudget_bits I hk).2)

end HasseCounting.Stack.SampleSweep
