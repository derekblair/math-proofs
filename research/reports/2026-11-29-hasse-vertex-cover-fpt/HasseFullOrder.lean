import HasseStage

/-! If the greedy matching covers every label, a surviving order
already specifies the entire extension. The word coefficient is one
for each such order, even when several different orders survive. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT HasseFixedCoreCount Odometer

/-- Filtering an extension to a core containing all labels changes
nothing. The order itself is the unique member of its fibre. -/
theorem fullOrder_card {I : Input} (c : List (Vertex I))
    (nd : c.Nodup) (allLabels : ∀ x, x ∈ c) (ok : c.Pairwise (fun a b => ¬ b < a)) :
    Nat.card (FixedExt c) = 1 := by
  have keep (l : List (Vertex I)) : l.filter (fun x => decide (x ∈ Core c)) = l :=
    List.filter_eq_self.mpr (fun x _ => decide_eq_true (show x ∈ Core c from allLabels x))
  let e : FixedExt c ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨c, nd, allLabels, ok, keep c⟩
      left_inv := fun x => Subtype.ext (x.property.2.2.2.symm.trans (keep x.val))
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp

theorem fullOrder_term {I : Input} (c : List (Vertex I)) (nd : c.Nodup)
    (len : c.length = I.n) (ok : c.Pairwise (fun a b => ¬ b < a)) :
    Ctrl.fixedNat c = 1 := by
  have full : c.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [List.toFinset_card_of_nodup nd, len, vertex_card])
  have allLabels (x : Vertex I) : x ∈ c := by
    rw [← List.mem_toFinset, full]
    exact Finset.mem_univ x
  have hit : ∀ ⦃a b : Vertex I⦄, a ⋖ b → a ∈ c ∨ b ∈ c :=
    fun a _ _ => Or.inl (allLabels a)
  have eq := Ctrl.fixedNat_eq c
  rw [Exec.fixed_eq, fixed_solve c nd hit ok, fullOrder_card c nd allLabels ok] at eq
  exact Nat.cast_injective (R := ℚ) eq

/-- The factorials stay in the ordinary consumer. A product of
naturals equal to one forces the word factor itself to be one. -/
theorem fullCore_coefficient (I : Input) (j : ℕ) (hv : Loop.valid I j = true)
    (h : (Exec.core I).length = I.n) :
    Cons.interpNat (pick (Exec.core I) (Loop.tuple I j)) = 1 := by
  have ok := (Loop.valid_iff I j).mp hv
  rw [violations_nil] at ok
  have term := fullOrder_term (pick (Exec.core I) (Loop.tuple I j))
    (pick_nodup _ (core_nodup I) (Loop.tuple_nodup hv))
    (by rw [length_pick _ (Loop.tuple_lt I j), Loop.length_tuple, h])
    (pick_pairwise _ (ok.imp fun p => p.2))
  rw [Cons.fixedNat_interpNat] at term
  exact Nat.dvd_one.mp ⟨_, term.symm⟩

/-- On this branch the number of surviving permutations is an
independent, computable specification for the output of the sweep. -/
theorem fullCore_count (I : Input) (h : (Exec.core I).length = I.n) :
    count I = (Exec.candidates I).card := by
  have eq := Ctrl.terms_eq I
  simp only [Loop.rounds, Loop.valid, beq_iff_eq, Loop.tuple] at eq
  rw [sum_orders (Exec.core I) (core_nodup I) Ctrl.fixedNat] at eq
  calc
    count I = ∑ c ∈ Exec.candidates I, Ctrl.fixedNat c := eq.symm
    _ = ∑ _c ∈ Exec.candidates I, (1 : ℕ) := by
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [Exec.candidates, Finset.mem_filter, List.mem_toFinset, List.mem_permutations] at hc
      exact fullOrder_term c (hc.1.nodup_iff.mpr (core_nodup I)) (hc.1.length_eq.trans h) hc.2
    _ = _ := by simp

end HasseCounting.Stack.SampleSweep
