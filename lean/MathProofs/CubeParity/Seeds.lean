import MathProofs.CubeParity.Lift
import MathProofs.CubeParity.Hamming

/-!
# Constant-field seeds

Both constructions reserve two distinct axes. One has weight a and will
be perturbed, the other is a unit and will certify the divisor condition.
-/

namespace CubeParity

def Seed (R a : ℕ) : Prop :=
  ∃ s : Multiset ℕ, weightSq (a ::ₘ 1 ::ₘ s) = R ^ 2 ∧
    Realizes (a ::ₘ 1 ::ₘ s) (fun z => z = R)

def plusAxis : Axis Unit := ⟨id, fun _ => 1, fun _ => rfl, fun _ => .inl rfl, fun _ => rfl⟩

theorem one_weight (R : ℕ) : Realizes {R} (fun z => z = R) := by
  refine ⟨Unit, inferInstance, [(R, plusAxis)], rfl, by simp [Compatible], ?_⟩
  intro x
  simp [field, plusAxis]

@[simp] theorem weightSq_single (R : ℕ) : weightSq {R} = R ^ 2 := by
  simp [weightSq]

theorem dyadic_seed {k a : ℕ} (hk : 3 ≤ k) (ha : 1 ≤ a) (hb : a ≤ 3 * 2 ^ (k - 3)) :
    Seed (2 ^ k) a := by
  obtain ⟨s, hs⟩ := synthesize hk ha hb
  exact ⟨s, hs.sq_eq.symm.trans (weightSq_single _), (one_weight _).refine hs⟩

variable {ι : Type} [DecidableEq ι]

private def axis (A : Signing ι) (i : ι) : Axis (Vertex ι) :=
  ⟨flip i, fun x => A.edge x i, flip_flip i, fun x => A.unit x i, fun x => A.symm x i⟩

private theorem axis_anti {A : Signing ι} (h : Fully A) {i j : ι} (hne : i ≠ j) :
    Anti (axis A i) (axis A j) :=
  fun x => ⟨flip_comm j i x, h x i j hne⟩

private theorem heavy_realization {a R m : ℕ} {A : Signing (Option (Fin m))}
    (hA : Fully A) (hf : ∀ x, (a : ℤ) * A.edge x none + ∑ i, A.edge x (some i) = (R : ℤ)) :
    Realizes (a ::ₘ Multiset.replicate m 1) (fun z => z = R) := by
  let l := List.ofFn fun i => ((1 : ℕ), axis A (some i))
  refine ⟨Vertex (Option (Fin m)), inferInstance, (a, axis A none) :: l, ?_, ?_, ?_⟩
  · simp only [weights_cons]
    unfold weights l
    rw [List.map_ofFn]
    change a ::ₘ (↑(List.ofFn fun _ : Fin m => (1 : ℕ)) : Multiset ℕ) = _
    rw [List.ofFn_const]
    rfl
  · apply compatible_cons.mpr
    constructor
    · intro b hb
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
      exact axis_anti hA (by simp)
    · apply List.pairwise_ofFn.mpr
      intro i j hij
      exact axis_anti hA (by simpa using hij.ne)
  · intro x
    rw [field_cons]
    simp only [field, l, List.map_ofFn, List.sum_ofFn, Function.comp_apply, Nat.cast_one, one_mul]
    exact hf x

private theorem weightSq_ones (m : ℕ) : weightSq (Multiset.replicate m 1) = m := by
  induction m with
  | zero => simp
  | succ m ih => simp [Multiset.replicate_succ, ih, Nat.add_comm]

theorem heavy_seed (k : ℕ) : Seed (2 ^ k) (2 ^ k - 1) := by
  obtain ⟨A,hA,hf⟩ := hamming_seed k
  have h := heavy_realization hA hf
  obtain ⟨u, hu⟩ : ∃ u, 2 ^ k = u + 1 := Nat.exists_eq_succ_of_ne_zero (by positivity)
  rw [hu, show 2 * (u + 1) - 1 = (2 * u) + 1 by omega, Multiset.replicate_succ] at h
  rw [hu]
  refine ⟨_, ?_, h⟩
  simp only [weightSq_cons, weightSq_ones, Nat.add_sub_cancel]
  ring

end CubeParity
