import HasseEmptyMount

namespace HasseCounting.Stack.PointEval.Two.Empty
open HasseVertexCoverFPT

variable (I : Input) (j : ℕ)

theorem retained_eq (h : Points.order I j = []) :
    Reader.retained I = Reader.kept (bit I j) (span I.n) := by
  rw [← Reader.retained_round I j]
  unfold bit
  congr 1
  rw [h,vertex_card]
  exact grid_span _

theorem magnitudes (h : Points.order I j = []) :
    ∃ A G β g : ℕ,
      (∀ i < (Reader.retained I).length,
        |numerator (entries ((Reader.retained I).getD i 0)) I.n| ≤ A ∧
        ((Reader.retained I).getD i 0 : ℤ) ≤ G) ∧
      |(if Reader.retained I = [] then 1 else (I.n.factorial : ℤ))| ≤ A ∧
      1 ≤ G ∧ A ≤ 2^β ∧ G < 2^g ∧
      Lagrange.lagBits (Reader.retained I).length g β + 2 ≤ pairBits I.n := by
  rw [retained_eq I j h]
  refine ⟨2 ^ budget I.n, span I.n, budget I.n, span I.n, ?_, ?_,
    by unfold span; omega, le_rfl, Nat.lt_two_pow_self, lag_le (Reader.kept_length_le _ _)⟩
  · intro i hi
    rw [List.getD_eq_getElem _ _ hi]
    have ht := Reader.mem_kept.mp (List.getElem_mem hi)
    obtain ⟨u,hu,_,he⟩ := ht
    rw [he]
    exact ⟨read_le hu, Int.ofNat_le.mpr hu⟩
  · split
    · rw [abs_one]
      exact_mod_cast (show 1 ≤ 2 ^ budget I.n from Nat.one_le_two_pow)
    · rw [abs_of_nonneg (by positivity)]
      exact Int.ofNat_le.mpr (factorial_le _)

theorem uniform (h : Points.order I j = []) :
    (Reader.retained I).length + pairBits I.n + roundCost I.n ≤
      2^80 * ((encodeInput I).length+1)^10 := by
  rw [retained_eq I j h, input_length]
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Reader.kept_length_le _ _) _) _).trans
    ((round_bound _).trans ?_)
  gcongr
  omega

/-! Exactly the private banks, excluding the shared label counter. -/
set_option backward.isDefEq.respectTransparency false
deriving instance Fintype for Det.Reg
deriving instance Fintype for Minor.Reg
deriving instance Fintype for Grid.Reg
deriving instance Fintype for Layout.Reg
deriving instance Fintype for Lagrange.Reg

noncomputable def scratch : List Port :=
  (((Finset.univ.erase Reg.size).image Port.work ∪ Finset.univ.image Port.grid) ∪
    Finset.univ.image Port.lag).toList

theorem scratch_mem (p : Port) : p ∈ scratch ↔
    (∃ u, u ≠ Reg.size ∧ Port.work u = p) ∨ (∃ u, Port.grid u = p) ∨ (∃ u, Port.lag u = p) := by
  simp [scratch]

theorem clear_of (B : Store Port) (hb : ∀ p ∈ scratch, B p = []) (ho : B .out = []) :
    Clear B := by
  constructor
  · intro u hu; apply hb; simp [scratch_mem,hu]
  · intro u; apply hb; simp [scratch_mem]
  · intro u; apply hb; simp [scratch_mem]
  · exact ho

theorem mount : Points.Mount loop layout .wd .out scratch := by
  constructor
  · let back : Port → Layout.Reg
      | .loop .size => .H
      | .work .size => .Nv
      | .work .y => .grid .G
      | .work .x => .grid .Mask
      | .work .z => .Wd
      | .work .q => .Qc
      | .work .left => .Pc
      | .work .right => .Dt
      | .work .base => .Bt
      | .grid u => u
      | _ => .H
    apply Function.LeftInverse.injective (g := back)
    intro u
    unfold layout
    split_ifs <;> subst_vars <;> rfl
  · rfl
  · rfl
  · intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hu
    unfold layout
    rw [ite_eq_right hu.1, ite_eq_right hu.2]
    split_ifs <;> simp [scratch_mem]
  · have hn : scratch.Nodup := Finset.nodup_toList _
    simp [hn,scratch_mem]
  · intro p hp u e
    subst p
    cases u <;> simp [loop,scratch_mem] at hp

theorem lag_mem (u : Lagrange.Reg) : lag u ∈ scratch := by
  cases u <;> simp [lag,scratch_mem]

/-- The bounded evaluation contract on an empty order. The unrestricted
EvalStage requires the same flow to work for every order. -/
theorem empty_round (h : Points.order I j = []) (B : Store Port)
    (hb : ∀ p ∈ scratch, B p = []) (ho : B .out = []) :
    let ts := Reader.retained I
    let t := fun i => ts.getD i 0
    let a := fun i => numerator (entries (t i)) I.n
    let d : ℤ := if ts = [] then 1 else I.n.factorial
    d ≠ 0 ∧
    (∀ i < ts.length, 0 < t i ∧ (a i : ℚ) / d =
      Exec.point (types (Points.order I j).length)
        (CoMoMGenericMinors.perturb (Points.roundD I j) (Points.roundB I j) (t i))
        (fun _ => 1) (Points.roundP I j)) ∧
    (∀ i i', i < ts.length → i' < ts.length → t i = t i' → i = i') ∧
    ts.length + pairBits I.n + roundCost I.n ≤ 2^80 * ((encodeInput I).length+1)^10 ∧
    ∃ s, Points.Evaluated loop layout lag I j .wd .out (Points.interpWidth I.n) B
      t a d ts.length (pairBits I.n) s ∧
      RunsLE (.seq prep (mounted wire))
        (Points.gridded loop layout I j .wd (Points.interpWidth I.n) B) s (roundCost I.n) := by
  intro ts t a d
  refine ⟨?_, ?_, ?_, uniform I j h, run I j B h (clear_of B hb ho)⟩
  · unfold d
    split
    · decide
    · exact_mod_cast Nat.factorial_ne_zero I.n
  · intro i hi
    have hn : ts ≠ [] := by intro e; rw [e] at hi; exact Nat.not_lt_zero _ hi
    refine ⟨Reader.point_pos hi, ?_⟩
    rw [round_value I j _ h]
    unfold d
    rw [ite_eq_right hn, Int.cast_natCast]
  · intro i i' hi hi' he
    exact Reader.point_inj hi hi' he

end HasseCounting.Stack.PointEval.Two.Empty
