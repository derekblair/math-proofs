import MathProofs.HasseJump.BagAtomLocalWidth

/-! # Time and full-table criteria by incident covers

The incident cover parameter is independent of the cutoff. At
width zero or one we use only the quadratic vertex bound for its
power. Larger widths allow a direct comparison in both directions.
-/

namespace HasseJump.Frontier.Exact.Atoms.Incident
open HasseTreedepth Param
open Active (OnFamily)
open District (power_poly)

theorem cube (P : Poset) : population P+2 ≤ (number P+2)^3 := by
  let q := number P
  have le : population P ≤ q + q*q*q :=
    (largest_bound P (treewidth (HasseAdj P.code.rel))).trans
      (Nat.add_le_add le_rfl (Nat.mul_le_mul_left (q*q) (width_le_number P)))
  change population P+2 ≤ (q+2)^3
  nlinarith [Nat.zero_le q,Nat.zero_le (q*q)]

noncomputable def measure (P : Poset) :=
  (number P+2)^(treewidth (HasseAdj P.code.rel)+1)

theorem demand_le (P : Poset) : demand P ≤ measure P ^ 3 := by
  let w := treewidth (HasseAdj P.code.rel)
  change (population P + 2)^(w+1) ≤ ((number P+2)^(w+1))^3
  rw [← pow_mul,Nat.mul_comm (w+1),pow_mul]
  exact Nat.pow_le_pow_left (cube P) _

theorem measure_le (P : Poset) : measure P ≤ demand P + (P.code.N+2)^2 := by
  by_cases two : 2 ≤ treewidth (HasseAdj P.code.rel)
  · exact (Nat.pow_le_pow_left (Nat.add_le_add_right (le_population P two) 2)
      (treewidth (HasseAdj P.code.rel)+1)).trans (Nat.le_add_right _ _)
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right (le_order P) 2)
    (treewidth (HasseAdj P.code.rel)+1)).trans
      ((Nat.pow_le_pow_right (Nat.succ_pos _) (show treewidth (HasseAdj P.code.rel)+1 ≤ 2 by omega)).trans
        (Nat.le_add_left _ _))

def Fits (A : Poset → Prop) :=
  PolyIn (fun x : {P : Poset // A P} => measure x.val) Power.scale

theorem fits_iff (A : Poset → Prop) : Atoms.Fits A ↔ Fits A := by
  have n : PolyIn (fun x : {P : Poset // A P} => x.val.code.N) Power.scale :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  unfold Atoms.Fits Fits
  exact ⟨fun h => (h.add (power_poly (n.add (PolyIn.const 2)) 2)).mono
    (fun x => measure_le x.val),fun h => (power_poly h 3).mono fun x => demand_le x.val⟩

theorem uniform_iff (A : Poset → Prop) :
    (∃ d, ∀ P, A P → active d P = true) ↔ Fits A :=
  (Atoms.uniform_iff A).trans (fits_iff A)

theorem writer_iff (A : Poset → Prop) :
    Power.Affordable treeModel A finalTable ↔ Fits A :=
  (Atoms.writer_iff A).trans (fits_iff A)

theorem family_iff (A : Poset → Prop) : OnFamily A demand ↔ OnFamily A measure := by
  constructor
  · intro h
    have n : OnFamily A (fun P => P.code.N) := ⟨fun _ => 1,1,fun _ _ => by simp⟩
    have p : PolyIn (fun P : Poset => (P.code.N+2)^2) (fun P => P.code.N) :=
      power_poly (PolyIn.self.add (PolyIn.const 2)) 2
    obtain ⟨g,e,le⟩ := h.add (n.poly p)
    exact ⟨g,e,fun P hp => (measure_le P).trans (le P hp)⟩
  intro h
  have p : PolyIn demand measure := (power_poly PolyIn.self 3).mono demand_le
  exact h.poly p

theorem fpt_iff (A : Poset → Prop) :
    Power.FPTOn treeModel A finalTable ↔ OnFamily A measure :=
  (Atoms.fpt_iff A).trans (family_iff A)

theorem cover_time (M : CostModel) :
    ∃ (time : Poset → ℕ) (C E : ℕ), M.Runs automaticJoint time ∧
      ∀ P, time P ≤ C * ((number P+2)^(219*(treewidth (HasseAdj P.code.rel)+1)) *
        (P.code.N+1))^E := by
  obtain ⟨time,C,E,run,bound⟩ := atom_time M
  refine ⟨time,C,E,run,fun P => ?_⟩
  refine (bound P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ?_) _))
  let w := treewidth (HasseAdj P.code.rel)
  have eq : 219*(w+1) = 3*(73*(w+1)) := by omega
  change (population P+2)^(73*(w+1)) ≤ (number P+2)^(219*(w+1))
  rw [eq,pow_mul (number P+2) 3]
  exact Nat.pow_le_pow_left (cube P) _

noncomputable def problem : Parameterized where
  I := Poset
  size P := P.code.N
  param := number

theorem fpt (M : CostModel) : FPTComputable M problem automaticJoint := by
  obtain ⟨time,C,E,run,bound⟩ := cover_time M
  refine ⟨time,run,fun q => C * ((q+2)^(219*(q+1)))^E,E,fun P => ?_⟩
  change time P ≤ C * ((number P+2)^(219*(number P+1)))^E * (P.code.N+1)^E
  rw [Nat.mul_assoc,← mul_pow]
  refine (bound P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ?_) _))
  exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_left _ (Nat.succ_le_succ
    (width_le_number P)))

end HasseJump.Frontier.Exact.Atoms.Incident
