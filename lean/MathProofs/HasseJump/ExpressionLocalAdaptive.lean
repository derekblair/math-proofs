import MathProofs.HasseJump.ExpressionLocalGuard

/-! # Charging the exact branch to the upper bound, including failed tests -/

namespace HasseJump.Clique.Search.LocalSupports
open HasseTreedepth Param Slots.Syntax Frontier.Exact
open Profiles (width)
open Parts (ByPalette vertices_bound)
open Exterior (Fast fast_input)
open Probe.Table (improved improved_time improved_bounds)

variable (d : Bool) (e : ℕ) {M : CostModel}

theorem pts_allowed : PTS M (allowed d e) := by
  have n : PTS M fun q : Bundle => q.1.code.N := (PTS.fst.comp pts_posetCode).comp pts_N
  have k : PTS M fun q : Bundle => q.2.1 := PTS.snd.fst'
  have s : PTS M fun q : Bundle => residual d q.1 := PTS.fst.comp (pts_residual d)
  exact PTS.le' (PTS.const 1) (District.pts_shrink ((n.add (PTS.const 1)).pow e)
    (PTS.const 2) (s.sub (k.mul k)))

theorem pts_send : PTS M (send d e) :=
  PTS.cond' (pts_allowed d e) PTS.fst (PTS.const empty)

theorem pts_select : PTS M (select d e) :=
  PTS.cond' (PTS.fst.comp (pts_allowed d e)) PTS.snd PTS.fst.snd'

def redirected (p : Poset) := send d e (initial d p)

theorem power_bound (p : Poset) :
    2^residual d (redirected d e p) ≤
      2^(Probe.budget d (width d p) * Probe.budget d (width d p)) * (p.code.N+1)^e := by
  rw [redirected,send]
  cases h : allowed d e (initial d p) with
  | false =>
    rw [Bool.cond_false,show residual d empty = 0 by rfl,pow_zero]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.succ_pos _))
  | true =>
    rw [Bool.cond_true]
    let k := (improved d p).1
    have le : k ≤ Probe.budget d (width d p) :=
      ((improved_bounds d p).2.trans (min_le_left _ _)).trans (Probe.budget_le d p)
    have rest := (allowed_iff d e (initial d p)).mp h
    dsimp only [initial] at rest ⊢
    have split : residual d p ≤ k*k + (residual d p - k*k) := by omega
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) split).trans ?_
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul le le)) rest

theorem charge : ByPalette d (fun _ => True) (fun p => budget d (redirected d e p)) := by
  have power : ByPalette d (fun _ => True) (fun p => 2^residual d (redirected d e p)) :=
    ⟨fun k => 2^(Probe.budget d k * Probe.budget d k),e,fun p _ => power_bound d e p⟩
  have le (p : Poset) :
      width d (redirected d e p) ≤ width d p ∧ (redirected d e p).code.N ≤ p.code.N := by
    rw [redirected,send]
    cases allowed d e (initial d p) with
    | true => exact ⟨le_rfl,le_rfl⟩
    | false => exact ⟨(Profiles.original_spec d empty).1.trans (Parts.width_pos p d),Nat.zero_le _⟩
  have tags : ByPalette d (fun _ => True)
      (fun p => Exterior.volume (width d (redirected d e p))) :=
    ⟨Exterior.volume,0,fun p _ => by
      rw [pow_zero,mul_one]
      exact Exterior.volume_mono (le p).1⟩
  have n : ByPalette d (fun _ => True) (fun p => (redirected d e p).code.N) :=
    (vertices_bound d _).poly (PolyIn.self.mono fun p => (le p).2)
  exact (power.add tags).add n

theorem adaptive_time (M : CostModel) : Fast M d (fun _ => True) (adaptive d e) := by
  have start : Fast M d (fun _ => True) (initial d) :=
    (fast_input M d _).pair (improved_time M d)
  have branch : Fast M d (fun _ => True) (fun p => assemble d (redirected d e p)) := by
    obtain ⟨t,run,fee⟩ := start.post (pts_send d e)
    have clock : ByPalette d (fun _ => True) t :=
      fee.poly (PolyIn.self.mono fun _ => Nat.le_add_right _ _)
    obtain ⟨⟨u,call,a⟩,b⟩ := time d M
    have cost := (charge d e).poly (PolyIn.comp (f := redirected d e) (a.add b) PolyIn.self)
    refine ⟨_,M.comp run call,(clock.add cost).poly (PolyIn.self.mono ?_)⟩
    intro p
    exact (Nat.add_assoc (t p) (u (redirected d e p)) (csize (assemble d (redirected d e p)))).le
  exact (start.pair branch).post (pts_select d e)

theorem optimal_tapes (M : CostModel) {A : Poset → Prop}
    (h : ByPalette d A (fun p => 2^residual d p)) :
    Exterior.Tapes M d A id :=
  ⟨assemble d,by_palette d M h,fun p _ => ⟨width d p,le_rfl,spec d p⟩⟩

theorem optimal_orders (M : CostModel) {A : Poset → Prop}
    (h : ByPalette d A (fun p => 2^residual d p)) :
    Exterior.Orders M d A id :=
  (optimal_tapes d M h).orders

/-- The guide need only be tested against the desired cap in the analysis.
On the exceptional inputs the first possible violation pays for the search. -/
theorem cap (p : Poset) (j : ℕ) (lo : width d p ≤ j)
    (small : j < (improved d p).1 →
      2^(residual d p - (j+1)*(j+1)) ≤ (p.code.N+1)^e) :
    (adaptive d e p).1 ≤ j := by
  by_cases ok : (improved d p).1 ≤ j
  · exact (adaptive_spec d e p).2.1.trans ok
  have gap : j+1 ≤ (improved d p).1 := Nat.lt_of_not_ge ok
  have test : allowed d e (initial d p) = true := by
    apply (allowed_iff d e _).mpr
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.sub_le_sub_left (Nat.mul_le_mul gap gap) (residual d p))).trans (small gap)
  rw [hit d e p test]
  exact (palette d p).le.trans lo

/-- No test for membership in the family, nor an algorithm for g, is required. -/
theorem capped_tapes (M : CostModel) {A : Poset → Prop} (g : ℕ → ℕ)
    (lo : ∀ p, A p → width d p ≤ g (width d p))
    (small : ∀ p, A p → g (width d p) < (improved d p).1 →
      2^(residual d p - (g (width d p)+1)*(g (width d p)+1)) ≤ (p.code.N+1)^e) :
    Exterior.Tapes M d A g := by
  obtain ⟨t,run,f,a,cost⟩ := adaptive_time d e M
  refine ⟨adaptive d e,⟨t,run,f,a,fun p _ => cost p trivial⟩,fun p hp => ?_⟩
  exact ⟨_,cap d e p _ (lo p hp) (small p hp),(adaptive_spec d e p).2.2⟩

theorem capped_orders (M : CostModel) {A : Poset → Prop} (g : ℕ → ℕ)
    (lo : ∀ p, A p → width d p ≤ g (width d p))
    (small : ∀ p, A p → g (width d p) < (improved d p).1 →
      2^(residual d p - (g (width d p)+1)*(g (width d p)+1)) ≤ (p.code.N+1)^e) :
    Exterior.Orders M d A g :=
  (capped_tapes d e M g lo small).orders

end HasseJump.Clique.Search.LocalSupports
