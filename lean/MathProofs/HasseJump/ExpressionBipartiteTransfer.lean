import MathProofs.HasseJump.ExpressionBipartiteBins
import MathProofs.HasseJump.ExpressionExteriorEquivalence
import MathProofs.HasseJump.FlatPalette

/-! # The two thresholds and the cost of reading a generated tape

The hypotheses below separate construction of the bipartite instance
and derivation of a placement from the numerical consequences. They
do not supply either construction. Bounds for the tape generator
need hold only on the image of the reduction.
-/

namespace HasseJump.Clique.Bipartite
open HasseTreedepth Param Search Search.Profiles Search.Exterior Slots.Syntax

variable {m b : ℕ} {a : Fin (3*m) → ℕ} {p : Poset}

/-- Obligations at one instance. The two expressions are undirected. -/
structure Instance (p : Poset) (a : Fin (3*m) → ℕ) (b : ℕ) : Prop where
  height : p.code.height ≤ 2
  positive : 0 < b
  lower : ∀ i, b < 4*a i
  upper : ∀ i, 2*a i < b
  fallback : Admits false (target false p) 152
  build : Partition a b → Admits false (target false p) 151
  forced : ∀ k ≤ 151, Admits false (target false p) k →
    151 ≤ k ∧ Nonempty (Placement a b)

theorem readings (h : p.code.height ≤ 2) (d : Bool) : width d p = width false p := by
  cases d
  · rfl
  · exact Flat.equal_width h

theorem gap (h : Instance p a b) (d : Bool) :
    (Partition a b ∧ width d p = 151) ∨ (¬ Partition a b ∧ width d p = 152) := by
  rw [readings h.height d]
  have spec := (original_spec false p).2.1
  have bound := (spec 152).mp h.fallback
  by_cases small : width false p ≤ 151
  · obtain ⟨lo,⟨slots⟩⟩ := h.forced _ small ((spec _).mpr le_rfl)
    exact .inl ⟨recover slots h.positive h.lower h.upper,le_antisymm small lo⟩
  · exact .inr ⟨fun yes => small ((spec 151).mp (h.build yes)),by omega⟩

theorem threshold (h : Instance p a b) (d : Bool) :
    width d p ≤ 151 ↔ Partition a b := by
  rcases gap h d with ⟨yes,eq⟩ | ⟨no,eq⟩
  · exact ⟨fun _ => yes,fun _ => eq.le⟩
  · exact ⟨fun small => by omega,fun yes => (no yes).elim⟩

section
variable {X : Type} [Code X] {M : CostModel} {d : Bool}
  {A : Poset → Prop} {f : X → Poset} {g : ℕ → ℕ}

/-- A finite maximum suffices on both answers. The output size
needed for reading the first coordinate is included in Fast. -/
theorem fixed_time {w : Poset → Bool} (fast : Fast M d A w)
    (make : PTS M f) (image : ∀ x, A (f x)) (bound : ∀ x, width d (f x) ≤ 152) :
    PT M fun x => w (f x) := by
  obtain ⟨t,run,c,e,limit⟩ := fast
  obtain ⟨u,pre,cost⟩ := make.1
  have after : PolyIn (fun x => t (f x)) (fun x => csize (f x)) := by
    refine ⟨Param.sup c 152,e,fun x => ?_⟩
    refine (Nat.le_add_right _ _).trans ((limit (f x) (image x)).trans ?_)
    exact Nat.mul_le_mul (Param.le_sup c (bound x))
      (Nat.pow_le_pow_left (Nat.succ_le_succ (f x).code.N_le_csize) _)
  exact ⟨_,M.comp pre run,cost.add (PolyIn.comp (f := id) after make.2)⟩

/-- No restriction on the approximation guarantee at 152 is necessary. -/
theorem decide_gap (gen : Tapes M d A g) (rounds : g 151 ≤ 151)
    (make : PTS M f) (image : ∀ x, A (f x)) (Y : X → Prop)
    (values : ∀ x, (Y x ∧ width d (f x) = 151) ∨ (¬ Y x ∧ width d (f x) = 152)) :
    ∃ test : X → Bool, PT M test ∧ ∀ x, test x = true ↔ Y x := by
  obtain ⟨w,fast,ok⟩ := gen
  have readBit : PTS M fun s : Source => decide (s.1 ≤ 151) := PTS.le' PTS.fst (PTS.const 151)
  have bound (x) : width d (f x) ≤ 152 := by
    rcases values x with ⟨_,e⟩ | ⟨_,e⟩ <;> omega
  refine ⟨_,fixed_time (fast.post readBit) make image bound,fun x => ?_⟩
  obtain ⟨k,le,t,pres,eq⟩ := ok (f x) (image x)
  have minimum := ((original_spec d (f x)).2.1 k).mp ⟨t,pres⟩
  change decide ((w (f x)).1 ≤ 151) = true ↔ Y x
  rw [eq,decide_eq_true_eq]
  change k ≤ 151 ↔ _
  rcases values x with ⟨yes,e⟩ | ⟨no,e⟩
  · rw [e] at le
    exact ⟨fun _ => yes,fun _ => le.trans rounds⟩
  · exact ⟨fun low => by omega,fun yes => (no yes).elim⟩

end
end HasseJump.Clique.Bipartite
