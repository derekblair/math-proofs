import HasseSweepMount

/-! The two remaining local programs and their uniform budgets. -/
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
    prepTime I + solveTime I ≤ multiplier k * ((encodeInput I).length+1)^degree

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
    cleanCost (Exec.core I).length I.n ≤ cleanupFactor k * ((encodeInput I).length+1)^3 := by
  let h := (Exec.core I).length
  let W := Layout.width h I.n + 2
  have hh : h ≤ 2*k := by
    unfold h
    rw [(Exec.core_perm I).length_eq, Finset.length_toList]
    exact chosen_le hk
  have he : Points.widthExp h ≤ 2^4*(2*k+1)^2 := by
    unfold Points.widthExp types
    nlinarith
  have hw : W ≤ Reader.countFactor k * (Reader.countFactor k * ((encodeInput I).length+1)) :=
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
    _ ≤ 10*(Reader.countFactor k * (Reader.countFactor k * ((encodeInput I).length+1)))^3 := by gcongr
    _ = _ := by unfold cleanupFactor; ring

theorem raise {x a L d D : ℕ} (h : x ≤ a*L^d) (hl : 1 ≤ L) (hd : d ≤ D) :
    x ≤ a*L^D := h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl hd))

noncomputable def bounded (P : Programs) : Points.EvalStageBounded Bus loop layout lag (.work .wd) (.work .out) where
  stage := stage P
  bcount := Reader.countFactor
  bpwidth := fun k => 8 * Reader.scale (2*k)^3
  bcost := fun k => cleanupFactor k + (P.multiplier k + factor P.multiplier k)
  exponent := max 5 (P.degree+1)
  primrec := ⟨Reader.countFactor_primitive,Reader.width_primitive,
    plus cleanup_prim (plus P.prim (factor_primitive P.prim))⟩
  hcount := by
    intro I k hk
    change (Reader.retained I).length ≤ _
    have h : (Reader.retained I).length ≤ limit I + 1 := by
      unfold Reader.retained limit
      rw [vertex_card]
      exact (Reader.kept_length_le _ _).trans (Nat.le_succ _)
    apply raise (d := 1) _ (by omega) (by omega)
    rw [pow_one]
    exact h.trans (limit_bound I hk)
  hpwidth := fun I _ hk => raise (Reader.width_bound I hk) (by omega) (by omega)
  hcost := by
    intro I k hk
    change totalCost P I ≤ _
    unfold totalCost
    rw [add_mul,add_mul]
    have h := P.bound I k hk
    exact Nat.add_le_add (raise (cleanup_bound I hk) (by omega) (by omega))
      (Nat.add_le_add (raise ((Nat.le_add_right _ _).trans h) (by omega) (by omega))
        (round_bound I hk P.multiplier P.degree _ ((Nat.le_add_left _ _).trans h)))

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

/-- The port obligations are discharged on this fixed bank. -/
theorem headline (P : Programs) : HasseCoverCountingFPT := by
  refine Points.headline_of_eval (bounded P) unit (slot z) (slot tmp) (slot aux) (slot save)
    (slot one) (slot point) (slot base) (slot total) (by decide) ?_
    (.work .spare) (.work .acc) (slot tmp) loop_inj rfl rfl ?_ ?_ (by decide) ?_ ?_
  · intro x hx
    change x ∈ scratch
    simp only [unit,Arith.Wiring.list,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [scratch_mem,slot]
  · intro x hx
    change x ∈ [Port.work Private.wd,.work .out,.work .spare,.work .acc] ++ scratch at hx
    cases x <;> simp [scratch_mem,slot] at hx ⊢
  · intro x hx y he
    subst x
    change loop y ∈ [Port.work Private.wd,.work .out,.work .spare,.work .acc] ++ scratch at hx
    cases y <;> simp [scratch_mem,slot,loop] at hx
  · change Port.work Private.acc ∉ Port.work Private.wd :: .work .out :: scratch
    simp [scratch_mem,slot]
  · intro x hx
    change x ∈ scratch
    simp only [unit,Arith.Wiring.list,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [scratch_mem,slot]

end HasseCounting.Stack.SampleSweep
