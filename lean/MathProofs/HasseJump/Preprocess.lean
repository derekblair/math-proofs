import MathProofs.HasseJump.Treewidth

/-! # Computing the covers before running the scheduled programme -/

namespace HasseJump

open Finset HasseTreedepth Param

variable {M : CostModel}

/-- Form the whole cover matrix from the order matrix. -/
def coverRows (P : PosetCode) : List (List Bool) :=
  (List.range P.N).map fun i => (List.range P.N).map (isCoverB (rowsOf P.lt) P.N i)

theorem coverRows_eq (P : PosetCode) : coverRows P = rowsOf (coversB P.rel) := by
  exact (rowsOf_eq_range _ (isCoverB (rowsOf P.lt) P.N)
    (fun i j => (isCoverB_eq P i.isLt j.isLt).symm)).symm

theorem entry_coverRows (P : PosetCode) (i j : Fin P.N) :
    entry (coverRows P) i j = coversB P.rel i j := by
  rw [coverRows_eq]
  exact getD_rowsOf _ i j

theorem pts_coverRows : PTS M coverRows := by
  have cell : PTS M fun q : (PosetCode × ℕ) × ℕ =>
      isCoverB (rowsOf q.1.1.lt) q.1.1.N q.1.2 q.2 :=
    (PTS.fst.fst'.pair (PTS.fst.snd'.pair PTS.snd)).comp pts_isCoverB
  have row : PTS M fun q : PosetCode × ℕ =>
      (List.range q.1.N).map (isCoverB (rowsOf q.1.lt) q.1.N q.2) :=
    PTS.map₂ ((PTS.fst.comp pts_N).comp PTS.range) cell
  exact PTS.map₂ (pts_N.comp PTS.range) row

/-- The schedule is supplied. Only order comparisons are supplied for the graph. -/
def ScheduledOrder (q : Poset × Schedule ℕ) : Prop :=
  ∃ (parent : Fin q.1.code.N → Option (Fin q.1.code.N)) (S : Schedule (Fin q.1.code.N)),
    IsSched parent S ∧ q.2 = mapS Fin.val S ∧
    ∀ x y, coversB q.1.code.rel x y = true → Anc parent x y ∨ Anc parent y x

abbrev OrderIn := {q : Poset × Schedule ℕ // ScheduledOrder q}

instance : Code OrderIn := Code.via Subtype.val Subtype.val_injective

def prepareOrder (x : OrderIn) : SchedIn :=
  ⟨(coverRows x.val.1.code, x.val.2), by
    obtain ⟨p, S, hs, he, _⟩ := x.property
    have : IsStrictOrder _ x.val.1.code.rel := x.val.1.isPoset
    refine ⟨_, p, S, hs, he, ?_⟩
    intro a b
    simp only [entry_coverRows]
    exact coversB_asym a b⟩

theorem pts_prepareOrder : PTS M prepareOrder := by
  have hv : PTS M fun x : OrderIn => x.val :=
    PTS.ident.recode (g := fun x : OrderIn => x.val) fun _ => rfl
  exact (((hv.fst'.comp pts_posetCode).comp pts_coverRows).pair hv.snd').recode fun _ => rfl

def runOrder (x : OrderIn) := runSched (prepareOrder x)

theorem runOrder_eq_maxBumps (x : OrderIn) (hn : 0 < x.val.1.code.N) :
    runOrder x = maxBumps (R := x.val.1.code.rel) univ := by
  have : IsStrictOrder _ x.val.1.code.rel := x.val.1.isPoset
  obtain ⟨p, S, hs, he, hc⟩ := x.property
  exact runSched_eq_maxBumps hn hc hs (prepareOrder x) he (entry_coverRows _)

private theorem short_list {n : ℕ} {l : List (Fin n)} (h : l.Nodup) : l.length ≤ n := by
  simpa [List.toFinset_card_of_nodup h] using card_le_univ l.toFinset

theorem csize_schedule {n : ℕ} {p : Fin n → Option (Fin n)} {S : Schedule (Fin n)}
    (hs : IsSched p S) : csize (mapS Fin.val S) ≤ 4 * (n + 1) ^ 3 := by
  have hl : (mapS Fin.val S).length ≤ n := by
    simpa [mapS] using short_list hs.nodup
  have hb : ∀ q ∈ mapS Fin.val S, csize q ≤ 3 * (n + 1) ^ 2 := by
    intro q hq
    obtain ⟨⟨v,a⟩, ha, rfl⟩ := List.mem_map.mp hq
    have hlen : a.length ≤ n := short_list (chain_nodup_of_sched hs (hs.chain _ ha))
    have h := csize_le_of_entries (l := a.map Fin.val) (m := n) (by
      intro i hi
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
      exact j.isLt)
    rw [List.length_map] at h
    change csize (v.val, a.map Fin.val) ≤ _
    rw [csize_prod, csize_nat]
    nlinarith [v.isLt]
  rw [csize_list]
  have h := sum_map_le_of_mem hb
  nlinarith [Nat.mul_le_mul_right (3 * (n + 1) ^ 2) hl]

theorem runOrder_correct (x : OrderIn) :
    runOrder x = maxBumps (R := x.val.1.code.rel) univ := by
  by_cases hn : 0 < x.val.1.code.N
  · exact runOrder_eq_maxBumps x hn
  obtain ⟨_, S, hs, he, _⟩ := x.property
  have hl : S.length ≤ x.val.1.code.N := by simpa using short_list hs.nodup
  have hz : S = [] := List.length_eq_zero_iff.mp (by omega)
  have hb := maxBumps_le_card_sub (R := x.val.1.code.rel) univ
  rw [card_univ, Fintype.card_fin] at hb
  have hr : runOrder x = 0 := by
    simp [runOrder, runSched, runIn, run, weightedRun, prepareOrder, he, hz, mapS]
  omega

theorem csize_orderIn (x : OrderIn) : csize x ≤ 12 * (x.val.1.code.N + 1) ^ 3 := by
  obtain ⟨_, S, hs, he, _⟩ := x.property
  change csize (x.val.1, x.val.2) ≤ _
  rw [csize_prod, he]
  have hp : csize x.val.1 ≤ _ := PosetCode.csize_le x.val.1.code
  nlinarith [csize_schedule hs]

def orderDepth (x : OrderIn) := depth (prepareOrder x).val

/-- Cost from the order matrix, including construction of all cover rows. -/
theorem runOrder_time (M : CostModel) :
    ∃ (time : OrderIn → ℕ) (C E : ℕ), M.Runs runOrder time ∧
      ∀ x, time x ≤ C * ((Q (orderDepth x + 2) + 1) * (x.val.1.code.N + 1)) ^ E := by
  obtain ⟨⟨tp, hrp, hp⟩, hsize⟩ := pts_prepareOrder (M := M)
  obtain ⟨tr, C, e, hrr, hr⟩ := runSched_time M
  have hx : PolyIn (fun x : OrderIn => csize x) (fun x => x.val.1.code.N) :=
    ⟨12, 3, csize_orderIn⟩
  obtain ⟨A, a, ha⟩ := PolyIn.comp (f := id) hp hx
  obtain ⟨B, b, hb⟩ := (PolyIn.comp (f := id) hsize hx).add (PolyIn.const 1)
  have hrun := M.comp hrp hrr
  refine ⟨_, A + C * B ^ e, a + (b + 1) * e, hrun, fun x => ?_⟩
  let n := x.val.1.code.N + 1
  let q := Q (orderDepth x + 2) + 1
  let w := q * n
  have hn : n ≤ w := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hq : q ≤ w := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hw : 1 ≤ w := Nat.le_trans (Nat.succ_pos _) hn
  have h1 : tp x ≤ A * w ^ (a + (b + 1) * e) :=
    (ha x).trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hn a).trans
      (Nat.pow_le_pow_right hw (by omega))))
  have h2 : q * (csize (prepareOrder x).val + 1) ≤ B * w ^ (b + 1) := by
    calc
      _ ≤ w * (B * w ^ b) := Nat.mul_le_mul hq ((hb x).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn b)))
      _ = _ := by ring
  rw [add_mul]
  refine Nat.add_le_add h1 ((hr _).trans ?_)
  calc
    _ ≤ C * (B * w ^ (b + 1)) ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
    _ = C * B ^ e * w ^ ((b + 1) * e) := by rw [mul_pow, pow_mul, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hw (Nat.le_add_left _ _))

def orderProblem : Parameterized where
  I := OrderIn
  size x := x.val.1.code.N
  param := orderDepth

theorem fpt_runOrder (M : CostModel) : FPTComputable M orderProblem runOrder := by
  obtain ⟨time, C, E, hr, ht⟩ := runOrder_time M
  refine ⟨time, hr, fun d => C * (Q (d + 2) + 1) ^ E, E, fun x => ?_⟩
  have h := ht x
  rw [mul_pow, ← mul_assoc] at h
  exact h

/-- Existence of a suitable schedule. The cost starts with the order and that schedule. -/
theorem runOrder_of_decomposition (M : CostModel) :
    ∃ (time : OrderIn → ℕ) (C E : ℕ), M.Runs runOrder time ∧
      ∀ (P : Poset) {t : ℕ} (D : Decomposition (HasseAdj P.code.rel) t),
        ∃ x : OrderIn, x.val.1 = P ∧ runOrder x = maxBumps (R := P.code.rel) univ ∧
          time x ≤ C * ((Q (D.height * (t + 1) - 1 + 2) + 1) * (P.code.N + 1)) ^ E := by
  obtain ⟨time, C, E, hr, ht⟩ := runOrder_time M
  refine ⟨time, C, E, hr, ?_⟩
  intro P t D
  obtain ⟨p, S, hs, hf, hc⟩ := schedule_of_decomposition D
  let x : OrderIn := ⟨(P, mapS Fin.val S), p, S, hs, rfl,
    fun a b h => hc a b (Or.inl ((coversB_eq_true P.code.rel).mp h))⟩
  have hd : orderDepth x ≤ D.height * (t + 1) - 1 :=
    depth_of_decomposition (prepareOrder x) D hs hf rfl
  exact ⟨x, rfl, runOrder_correct x, (ht x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Q_mono (Nat.add_le_add_right hd 2)) 1)) E))⟩

end HasseJump
