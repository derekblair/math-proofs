import MathProofs.HasseJump.SignedDecisions

/-! # A unit of positive weight per block

Each block induces a complete bipartite graph. A forward constraint
adds all its cross pairs and adds the reverse pairs on unequal values.
Only good pairs within a block pay one. Other weights may be zero or
negative, so the score bound also applies to nonnegative instances.
-/

namespace HasseJump.Clique.Grid
open HasseTreedepth Finset SignedDecisions

variable {V B X : Type}
  (b : V → B) (v : V → X) (up : V → Bool) (F : B → B → Prop)
  (R : V → V → Prop) (w : V × V → ℤ) (good : B → X → X → Prop)

abbrev Wiring : Prop :=
  ∀ a c, Covers R a c ↔ up a = false ∧ up c = true ∧
    (b a = b c ∨ F (b a) (b c) ∨ (F (b c) (b a) ∧ v a ≠ v c))

abbrev Prize (a c : V) : Prop :=
  up a = false ∧ up c = true ∧ b a = b c ∧ good (b a) (v a) (v c)

abbrev Rewards : Prop :=
  ∀ a c, (Prize b v up good a c → w (a,c) = 1) ∧
    (¬ Prize b v up good a c → w (a,c) ≤ 0)

abbrev Compatible (l r : B → X) : Prop :=
  (∀ i, good i (l i) (r i)) ∧ ∀ i j, F i j → l j = r i

variable [Fintype V]

def paid (S : Selection V) := (arcsOf S).filter fun e => 0 < w e

variable {b v up F R w good} {S : Selection V}

theorem paid_iff (hw : Rewards b v up w good) {a c : V} :
    (a,c) ∈ paid w S ↔ S a c = true ∧ Prize b v up good a c := by
  rw [paid,mem_filter,mem_arcsOf]
  exact and_congr_right fun _ =>
    ⟨fun pos => Classical.byContradiction fun no => pos.not_ge ((hw a c).2 no),
      fun ok => by rw [(hw a c).1 ok]; exact zero_lt_one⟩

theorem score_le_paid (hw : Rewards b v up w good) (S : Selection V) :
    score w S ≤ ((paid w S).card : ℤ) := by
  unfold score paid
  calc
    _ ≤ ∑ e ∈ arcsOf S, (if 0 < w e then (1 : ℤ) else 0) := by
      apply sum_le_sum
      rintro ⟨a,c⟩ _
      split
      · rename_i pos
        have ok : Prize b v up good a c := by
          by_contra no
          exact pos.not_ge ((hw a c).2 no)
        exact ((hw a c).1 ok).le
      · rename_i no
        exact le_of_not_gt no
    _ = _ := by rw [sum_boole]

variable [DecidableEq V] [DecidableRel R] [IsStrictOrder V R]

theorem rectangle (ok : Feasible (coversB R) S) {a c d e : V}
    (ac : S a c = true) (de : S d e = true) (ae : Covers R a e) (dc : Covers R d c) :
    a = d ∧ c = e := by
  obtain ⟨u,m,real,_⟩ := feasible_witness ok
  have order := pos_of_mem_exts m
  have left := ((selOf_eq_true R).mp (real _ _ ac)).1
  have right := ((selOf_eq_true R).mp (real _ _ de)).1
  have first := order.2 _ _ ae.1
  have second := order.2 _ _ dc.1
  exact ⟨order.1.1 (by omega),order.1.1 (by omega)⟩

theorem paid_inj (h : Wiring b v up F R) (hw : Rewards b v up w good)
    (ok : Feasible (coversB R) S) :
    Set.InjOn (fun e : V × V => b e.1) ↑(paid w S) := by
  rintro ⟨a,c⟩ ac ⟨d,e⟩ de (eq : b a = b d)
  obtain ⟨s,lo,hi,bc,_⟩ := (paid_iff hw).mp ac
  obtain ⟨t,ld,he,be,_⟩ := (paid_iff hw).mp de
  obtain ⟨rfl,rfl⟩ := rectangle ok s t ((h a e).mpr ⟨lo,he,Or.inl (eq.trans be)⟩)
    ((h d c).mpr ⟨ld,hi,Or.inl (eq.symm.trans bc)⟩)
  rfl

theorem score_bound [Fintype B] [DecidableEq B]
    (h : Wiring b v up F R) (hw : Rewards b v up w good)
    (ok : Feasible (coversB R) S) : score w S ≤ (Fintype.card B : ℤ) := by
  have le := score_le_paid hw S
  rw [← card_image_of_injOn (paid_inj h hw ok)] at le
  exact le.trans (Int.ofNat_le.mpr (card_le_univ _))

end HasseJump.Clique.Grid
