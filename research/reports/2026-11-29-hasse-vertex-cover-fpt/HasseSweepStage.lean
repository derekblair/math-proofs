import HasseSweepMount

/-! Costs of retained samples and interpolation. Keep the label count as
the size variable until the interface with the encoded-input controller. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT
set_option maxHeartbeats 1000000

structure Programs where
  prepare : Flow Reg
  solve : Flow Reg
  prepTime : Input → ℕ
  solveTime : Input → ℕ
  prep : ∀ I j, RunsLE prepare (masked (context I j) 0 (limit I) (bit I j))
    (masked (context I j) (width I) (limit I) (bit I j)) (prepTime I)
  point : ∀ I j, j < Loop.rounds I → Loop.valid I j = true →
    Kernel solve (context I j) (width I) (Reader.retained I).length
      (Reader.retained I) (numerator I j) (solveTime I)
  multiplier : ℕ → ℕ
  prim : Nat.Primrec multiplier
  degree : ℕ
  bound : ∀ I k, hasCoverAtMost I k →
    prepTime I + solveTime I ≤ multiplier k * (I.n+1)^degree

noncomputable def totalCost (P : Programs) (I : Input) :=
  cleanCost (Exec.core I).length I.n + (P.prepTime I + roundCost I (P.solveTime I))

noncomputable def stage (P : Programs) : Points.EvalStage Bus loop layout lag (.work .wd) (.work .out) where
  points := Reader.sample
  nums := fun I j i => (Reader.value I j i).num
  den := fun _ _ => 1
  count := fun I => (Reader.retained I).length
  pwidth := width
  flow := mounted P.prepare P.solve
  cost := totalCost P
  scratch := scratch
  nodup := mount.nodup
  ne_r := mount.ne_r
  mounts := mount
  lag_mem := lag_mem
  lag_disj := by
    intro x y
    unfold layout
    split_ifs <;> cases x <;> intro h <;> cases h
  lag_inj := by
    let back : Bus → Lagrange.Reg
      | .work (.reg .idx) => .cnt
      | .work (.reg .tab) => .tab
      | .work (.reg .den) => .den
      | .work (.reg .pw) => .pw
      | .work (.lag u) => u
      | _ => .cnt
    exact Function.LeftInverse.injective (g := back) (by intro u; cases u <;> rfl)
  hinj := fun _ _ _ hi hj he => Reader.point_inj hi hj he
  hpos := fun _ _ hi => Reader.point_pos hi
  hval := by
    intro I j i hi
    have hk : hasCoverAtMost I (Exec.core I).length := by
      refine ⟨selected I,selected_cover I,?_⟩
      rw [(Exec.core_perm I).length_eq,Finset.length_toList,chosen,Finset.card_map]
    rw [Int.cast_one]
    exact (Reader.sample_pair I j i hi hk).1
  himage := Reader.retained_grid
  hden := fun _ _ => one_ne_zero
  hwidth := fun I => Reader.width_output _ _
  magnitudes := Reader.magnitudes
  runs := by
    intro I j hj hv B hb ho
    refine ⟨_,evaluated I j B hb ho (width I) (Reader.retained I) (numerator I j),?_⟩
    rw [initial I j B hb]
    exact invoke_runs (.seq clean (.seq P.prepare (fromMask P.solve))) (Sum.inl (Sum.inl (Sum.inl ()))) rfl wire (rest I j B)
      (((clean_runs (context I j) (limit I) (bit I j)).le le_rfl).seq
        ((P.prep I j).seq (round_runs I j _ _ (P.point I j hj hv))))

def cleanupFactor (k : ℕ) := 10 * (Reader.countFactor k * Reader.countFactor k)^3

theorem cleanup_prim : Nat.Primrec cleanupFactor :=
  HasseCounting.times (Nat.Primrec.const 10) (power
    (HasseCounting.times Reader.countFactor_primitive Reader.countFactor_primitive)
    (Nat.Primrec.const 3))

theorem cleanup_bound (I : Input) {k : ℕ} (hk : hasCoverAtMost I k) :
    cleanCost (Exec.core I).length I.n ≤ cleanupFactor k * (I.n+1)^3 := by
  let h := (Exec.core I).length
  let W := Layout.width h I.n + 2
  have hh : h ≤ 2*k := by
    unfold h
    rw [(Exec.core_perm I).length_eq, Finset.length_toList]
    exact chosen_le hk
  have he : Points.widthExp h ≤ 2^4*(2*k+1)^2 := by
    unfold Points.widthExp types
    nlinarith
  have hw : W ≤ Reader.countFactor k * (Reader.countFactor k * (I.n+1)) :=
    (Points.width_two_pow _ _).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he)
      (limit_bound I hk))
  have hm : 2*h+2 ≤ W := by unfold W Layout.width types; poly_le'
  have hc : h*(h+3) ≤ W := by unfold W Layout.width types; poly_le'
  have hw' : Layout.width h I.n + 1 ≤ W := Nat.le_succ _
  calc
    _ ≤ W + W + W + 2*(W*W*W) + 5 := by
      change cleanCost h I.n ≤ _
      unfold cleanCost
      dsimp only
      gcongr
    _ ≤ 10*W^3 := by nlinarith [Nat.pow_le_pow_right (show 1 ≤ W by omega) (show 1 ≤ 3 by decide)]
    _ ≤ 10*(Reader.countFactor k * (Reader.countFactor k * (I.n+1)))^3 := by gcongr
    _ = _ := by unfold cleanupFactor; ring

theorem raise {x a L d D : ℕ} (h : x ≤ a*L^d) (hl : 1 ≤ L) (hd : d ≤ D) :
    x ≤ a*L^D := h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl hd))

theorem retained_succ_le (I : Input) {k : ℕ} (hk : hasCoverAtMost I k) :
    (Reader.retained I).length + 1 ≤ Reader.countFactor k * (I.n+1) := by
  refine le_trans ?_ (limit_bound I hk)
  unfold Reader.retained limit
  rw [vertex_card]
  exact Nat.add_le_add_right (Reader.kept_length_le _ _) _

/-- A column of the input table has one bit per label. Convert a
label bound only after all products and iterations have been charged. -/
theorem labels_to_input (I : Input) {x a e d : ℕ}
    (h : x ≤ a * (I.n+1)^e) (hd : e ≤ 2*d) :
    x ≤ a * 2^d * ((encodeInput I).length+1)^d := by
  have square : (I.n+1)^2 ≤ 2*((encodeInput I).length+1) := by
    rw [input_length]
    nlinarith
  calc
    _ ≤ a * (I.n+1)^(2*d) := raise h (Nat.succ_pos _) hd
    _ = a * ((I.n+1)^2)^d := by rw [pow_mul]
    _ ≤ a * (2*((encodeInput I).length+1))^d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left square _)
    _ = _ := by rw [mul_pow,Nat.mul_assoc]

/-- The sweep has degree at most max 5 (d+1) in the number of labels.
Round up after halving. Four covers interpolation and the controller. -/
def evaluationDegree (d : ℕ) := max 4 ((d+2)/2)

theorem degree_covers (d : ℕ) : max 8 (d+1) ≤ 2 * evaluationDegree d := by
  unfold evaluationDegree
  omega

def sweepFactor (P : Programs) (k : ℕ) :=
  cleanupFactor k + (P.multiplier k + factor P.multiplier k)

theorem sweepFactor_prim (P : Programs) : Nat.Primrec (sweepFactor P) :=
  plus cleanup_prim (plus P.prim (factor_primitive P.prim))

theorem totalCost_labels (P : Programs) (I : Input) (k : ℕ) (hk : hasCoverAtMost I k) :
    totalCost P I ≤ sweepFactor P k * (I.n+1)^max 5 (P.degree+1) := by
  unfold totalCost sweepFactor
  rw [add_mul,add_mul]
  have h := P.bound I k hk
  exact Nat.add_le_add (raise (cleanup_bound I hk) (by omega) (by omega))
    (Nat.add_le_add (raise ((Nat.le_add_right _ _).trans h) (by omega) (by omega))
      (round_bound I hk P.multiplier P.degree _ ((Nat.le_add_left _ _).trans h)))

noncomputable def bounded (P : Programs) : Points.EvalStageBounded Bus loop layout lag (.work .wd) (.work .out) where
  stage := stage P
  bcount := Reader.countFactor
  bpwidth := fun k => 8 * Reader.scale (2*k)^3
  bcost := fun k => sweepFactor P k * 2^(evaluationDegree P.degree)
  exponent := evaluationDegree P.degree
  primrec := ⟨Reader.countFactor_primitive,Reader.width_primitive,
    HasseCounting.times (sweepFactor_prim P) (Nat.Primrec.const (2^(evaluationDegree P.degree)))⟩
  hcount := by
    intro I k hk
    have le : I.n+1 ≤ (encodeInput I).length+1 := by rw [input_length]; omega
    have count := (Nat.le_succ _).trans (retained_succ_le I hk)
    have pos : evaluationDegree P.degree ≠ 0 := by unfold evaluationDegree; omega
    exact count.trans (Nat.mul_le_mul_left _ (le.trans (Nat.le_self_pow pos _)))
  hpwidth := fun I _ hk => raise (Reader.width_bound I hk) (Nat.succ_pos _)
    (by unfold evaluationDegree; omega)
  hcost := by
    intro I k hk
    exact labels_to_input I (totalCost_labels P I k hk)
      ((show max 5 (P.degree+1) ≤ max 8 (P.degree+1) by omega).trans (degree_covers P.degree))

open Reg

def unit : Arith.Wiring Bus :=
  ⟨slot a, slot b, slot c, slot d, slot e, slot f, slot g⟩

theorem loop_inj : Function.Injective loop := by
  let back : Bus → Loop.Reg
    | .size => .width
    | .source => .table
    | .work (.reg .core) => .size
    | .work (.reg .counts) => .census
    | .work (.loop u) => u
    | _ => .width
  exact Function.LeftInverse.injective (g := back) (by intro u; cases u <;> rfl)

/-- For A retained samples in words of width W the inner passes
cost O((A+1)² (W+1) (W+A+1)) in total. Use the linear count bound
twice and the cubic bound twice. -/
def lagFactor (k : ℕ) :=
  2^12 * (Reader.countFactor k)^2 * (8 * Reader.scale (2*k)^3 + Reader.countFactor k)^2

theorem lagFactor_prim : Nat.Primrec lagFactor :=
  HasseCounting.times
    (HasseCounting.times (Nat.Primrec.const (2^12))
      (power Reader.countFactor_primitive (Nat.Primrec.const 2)))
    (power (plus Reader.width_primitive Reader.countFactor_primitive) (Nat.Primrec.const 2))

theorem lag_bound (I : Input) {k : ℕ} (hk : hasCoverAtMost I k) :
    Lagrange.lagrangeCost (Reader.retained I).length (width I) (Points.interpWidth I.n) ≤
      lagFactor k * (I.n+1)^8 := by
  let N := I.n+1
  let W := 8 * Reader.scale (2*k)^3
  let C := Reader.countFactor k
  have wide : Points.interpWidth I.n ≤ width I := Reader.width_output _ _
  have hc : (Reader.retained I).length + 1 ≤ C*N := retained_succ_le I hk
  have hsum : width I + (Reader.retained I).length + 1 ≤ (W+C)*N^3 := by
    rw [Nat.add_assoc, Nat.add_mul]
    exact Nat.add_le_add (Reader.width_labels I hk)
      (hc.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)))
  have hw : width I + 1 ≤ (W+C)*N^3 := by omega
  refine (Lagrange.lagrangeCost_mixed _ _ _ ((Points.interpWidth_pos _).trans wide) wide).trans ?_
  calc
    _ ≤ 2^12 * (C*N)^2 * ((W+C)*N^3) * ((W+C)*N^3) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 2)) hw) hsum
    _ = _ := by unfold lagFactor C W N; ring

def pointFactor (P : Programs) (k : ℕ) := sweepFactor P k + lagFactor k

theorem pointFactor_prim (P : Programs) : Nat.Primrec (pointFactor P) :=
  plus (sweepFactor_prim P) lagFactor_prim

/-- Sum the two costs while both are still in label count. The generic
evaluation interface also bounds count and width by the cost exponent,
which would lose the separate degrees used here. -/
theorem pointCost_labels (P : Programs) (I : Input) (k : ℕ) (hk : hasCoverAtMost I k) :
    (Points.pointOf (stage P)).cost I ≤ pointFactor P k * (I.n+1)^max 8 (P.degree+1) := by
  unfold pointFactor
  rw [Nat.add_mul]
  exact Nat.add_le_add
    (raise (totalCost_labels P I k hk) (Nat.succ_pos _) (by omega))
    (raise (lag_bound I hk) (Nat.succ_pos _) (le_max_left _ _))

theorem pointCost_bound (P : Programs) (I : Input) (k : ℕ) (hk : hasCoverAtMost I k) :
    (Points.pointOf (stage P)).cost I ≤
      pointFactor P k * 2^(evaluationDegree P.degree) *
        ((encodeInput I).length+1)^(evaluationDegree P.degree) :=
  labels_to_input I (pointCost_labels P I k hk) (degree_covers P.degree)

/-- The multiplicands, counters and arithmetic unit all use scratch
stacks of the point stage. The accumulator lives outside that set. -/
theorem factorial_scratch :
    ∀ x ∈ slot z :: slot tmp :: slot aux :: slot save :: slot one :: slot point ::
      slot base :: slot total :: unit.list, x ∈ scratch := by
  intro x hx
  simp only [unit, Arith.Wiring.list, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [scratch_mem, slot]

theorem controller_work :
    ∀ x ∈ Port.work Private.wd :: .work .out :: .work .spare :: .work .acc :: scratch,
      ∃ a, x = Port.work a := by
  intro x hx
  cases x <;> simp [scratch_mem, slot] at hx ⊢

theorem controller_disjoint :
    ∀ x ∈ Port.work Private.wd :: .work .out :: .work .spare :: .work .acc :: scratch,
      ∀ y, loop y ≠ x := by
  intro x hx y he
  subst x
  cases y <;> simp [scratch_mem, slot, loop] at hx

theorem accumulator_fresh :
    Port.work Private.acc ∉ Port.work Private.wd :: .work .out :: scratch := by
  simp [scratch_mem, slot]

theorem addition_scratch : ∀ x ∈ slot tmp :: unit.list, x ∈ scratch := by
  intro x hx
  apply factorial_scratch
  simp only [List.mem_cons] at hx ⊢
  tauto

/-- The fixed wiring adds no further power of input length. -/
theorem programTime (P : Programs) : BooleanTime (evaluationDegree P.degree) := by
  have eq : evaluationDegree P.degree = max 4 (evaluationDegree P.degree) := by
    unfold evaluationDegree
    omega
  rw [eq]
  exact Points.time_of_points (Points.pointOf (stage P)) unit (slot z) (slot tmp) (slot aux) (slot save)
    (slot one) (slot point) (slot base) (slot total) (by decide) factorial_scratch
    (.work .spare) (.work .acc) (slot tmp) loop_inj rfl rfl
    controller_work controller_disjoint (by decide) accumulator_fresh addition_scratch
    (fun k => pointFactor P k * 2^(evaluationDegree P.degree))
    (evaluationDegree P.degree)
    (HasseCounting.times (pointFactor_prim P) (Nat.Primrec.const (2^(evaluationDegree P.degree))))
    (pointCost_bound P)

theorem headline (P : Programs) : HasseCoverCountingFPT :=
  (programTime P).original

end HasseCounting.Stack.SampleSweep
