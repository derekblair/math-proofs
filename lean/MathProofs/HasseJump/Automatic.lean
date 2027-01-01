import MathProofs.HasseJump.Preprocess

/-! # An unconditional schedule from the vertex count

Use the chain forest of Codes. No decomposition or parent oracle is required.
The depth bound is linear in the order size.
-/
namespace HasseJump
open HasseTreedepth Param Finset

variable {n : ℕ}

private theorem vals (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

private theorem prefix_chain (i : Fin n) :
    Chain chainParent i ((List.finRange n).take i.val) := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => exact Chain.root _ (by simp [chainParent])
  | succ i ih =>
    change Chain _ _ ((List.finRange n).take (i + 1))
    rw [List.take_succ_eq_append_getElem (by simp; omega)]
    apply Chain.cons
    · simp [chainParent]
    · rw [List.getElem_finRange]; exact ih (by omega)

def chainSchedule (n : ℕ) : Schedule (Fin n) :=
  (List.finRange n).reverse.map fun i => (i, (List.finRange n).take i.val)

theorem chainSchedule_valid (n : ℕ) : IsSched chainParent (chainSchedule n) := by
  have e : (chainSchedule n).map Prod.fst = (List.finRange n).reverse := by
    simp [chainSchedule, Function.comp_def]
  have ix (i : Fin n) : (List.finRange n).reverse.idxOf i = n - 1 - i.val := by
    have h : n - 1 - i.val < (List.finRange n).reverse.length := by simp; omega
    have g : (List.finRange n).reverse[n - 1 - i.val] = i := by
      rw [List.getElem_reverse, List.getElem_finRange]
      apply Fin.ext
      simp
      omega
    have nd : (List.finRange n).reverse.Nodup := by simp [List.nodup_finRange]
    simpa only [g] using nd.idxOf_getElem _ h
  constructor
  · simp [e, List.nodup_finRange]
  · intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact prefix_chain i
  · intro i; rw [e]; exact List.mem_reverse.mpr (List.mem_finRange _)
  · intro p hp y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    have h := List.mem_map_of_mem (f := Fin.val) hy
    simp only [List.map_take, vals, List.take_range, List.mem_range] at h
    rw [e, ix, ix]
    change n - 1 - i.val < _
    omega

def scheduleRows (n : ℕ) : Schedule ℕ :=
  (List.range n).map fun j => (n - 1 - j, List.range (n - 1 - j))

theorem scheduleRows_eq (n : ℕ) : scheduleRows n = mapS Fin.val (chainSchedule n) := by
  unfold scheduleRows mapS chainSchedule
  rw [← vals n, List.finRange_reverse, List.map_map, List.map_map, List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, List.map_take, vals, List.take_range, min_eq_left i.rev.isLt.le]
  have h : i.rev.val = n - 1 - i.val := by simp [Fin.rev]; omega
  rw [h]

theorem pts_scheduleRows {M : CostModel} : PTS M scheduleRows := by
  have p : PTS M fun q : ℕ × ℕ => q.1 - 1 - q.2 :=
    (PTS.fst.sub (PTS.const 1)).sub PTS.snd
  exact PTS.map₂ PTS.range (p.pair (p.comp PTS.range))

def automaticInput (P : Poset) : OrderIn :=
  ⟨(P, scheduleRows P.code.N), chainParent, chainSchedule _, chainSchedule_valid _,
    scheduleRows_eq _, fun a b _ => (chainForest (fun _ _ => True)).comparable a b trivial⟩

theorem pts_automaticInput {M : CostModel} : PTS M automaticInput :=
  (PTS.ident.pair ((pts_posetCode.comp pts_N).comp pts_scheduleRows)).recode fun _ => rfl

def runAutomatic (P : Poset) := runOrder (automaticInput P)

theorem runAutomatic_correct (P : Poset) :
    runAutomatic P = maxBumps (R := P.code.rel) univ := runOrder_correct _

theorem automaticDepth (P : Poset) : orderDepth (automaticInput P) ≤ P.code.N - 1 := by
  apply maxList_le
  intro a ha
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
  change q ∈ scheduleRows P.code.N at hq
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
  simp

/-- End-to-end time including schedule generation. -/
theorem runAutomatic_time (M : CostModel) :
    ∃ time, M.Runs runAutomatic time ∧
      PolyIn time (fun P : Poset => (Q (P.code.N - 1 + 2) + 1) * (P.code.N + 1)) := by
  obtain ⟨⟨ta, ra, ha⟩, _⟩ := pts_automaticInput (M := M)
  obtain ⟨tr, C, E, rr, hr⟩ := runOrder_time M
  let s := fun P : Poset => (Q (P.code.N - 1 + 2) + 1) * (P.code.N + 1)
  have hsize : PolyIn (fun P : Poset => csize P) s := by
    refine ⟨6, 2, fun P => ?_⟩
    have h : P.code.N + 1 ≤ s P := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    change csize P.code ≤ _
    exact (PosetCode.csize_le P.code).trans (by nlinarith)
  have run := M.comp ra rr
  refine ⟨_, run, (PolyIn.comp (f := id) ha hsize).add ⟨C, E, fun P => ?_⟩⟩
  apply (hr (automaticInput P)).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  exact Nat.le_succ_of_le (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (Q_mono (Nat.add_le_add_right (automaticDepth P) 2)) 1))

end HasseJump
