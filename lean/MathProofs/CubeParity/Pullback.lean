import MathProofs.CubeParity.Axis

/-!
# Pulling signed involutions back to a cube

Starting at any state, apply the steps indicated by the vertex bits.
Commutation and involutivity make each bit flip act by the corresponding
step. Neither a free action nor a transitive action is required.
-/

namespace CubeParity

variable {X : Type} {n : ℕ}

private def walk (a : Fin n → Axis X) (x : Vertex (Fin n)) (z : X) : List (Fin n) → X
  | [] => z
  | i :: l => if x i then (a i).step (walk a x z l) else walk a x z l

private theorem walk_skip (a : Fin n → Axis X) (x : Vertex (Fin n)) (z : X)
    {i : Fin n} {l : List (Fin n)} (hi : i ∉ l) :
    walk a (flip i x) z l = walk a x z l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at hi
    rw [walk, walk, flip_other (Ne.symm hi.1), ih hi.2]

private theorem walk_flip (a : Fin n → Axis X) (ha : Pairwise fun i j => Anti (a i) (a j))
    (x : Vertex (Fin n)) (z : X) {i : Fin n} {l : List (Fin n)}
    (hl : l.Nodup) (hi : i ∈ l) :
    walk a (flip i x) z l = (a i).step (walk a x z l) := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hl
    rw [walk, walk]
    by_cases hij : i = j
    · subst j
      rw [flip_same, walk_skip _ _ _ hj]
      cases h : x i <;> simp [Axis.twice]
    · rw [flip_other (Ne.symm hij), ih hl ((List.mem_cons.mp hi).resolve_left hij)]
      cases x j
      · rfl
      · exact (ha hij _).1

/-- A unit-weight realization gives an ordinary fully frustrated signing
with the prescribed pointwise degree property in exactly that dimension. -/
theorem Realizes.to_cube {P : ℤ → Prop} (h : Realizes (Multiset.replicate n 1) P) :
    ∃ A : Signing (Fin n), Fully A ∧ ∀ x, P (degree A x) := by
  obtain ⟨X, ⟨z⟩, L, hw, hc, hp⟩ := h
  have hn : L.length = n := by
    simpa [weights] using congrArg Multiset.card hw
  subst n
  let a (i : Fin L.length) := (L.get i).2
  have ha : Pairwise fun i j => Anti (a i) (a j) := by
    have hpw := List.pairwise_iff_get.mp hc
    intro i j hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hpw i j hlt
    · exact (hpw j i hgt).symm
  let π (x : Vertex (Fin L.length)) := walk a x z (List.finRange L.length)
  have hπ (i : Fin L.length) (x) : π (flip i x) = (a i).step (π x) :=
    walk_flip a ha x z (List.nodup_finRange _) (List.mem_finRange i)
  let A : Signing (Fin L.length) :=
    { edge := fun x i => (a i).sign (π x)
      unit := fun x i => (a i).unit (π x)
      symm := fun x i => by rw [hπ]; exact (a i).symm _ }
  refine ⟨A, ?_, ?_⟩
  · intro x i j hij
    simp only [A, hπ]
    exact (ha hij (π x)).2
  · intro x
    have h1 (i : Fin L.length) : (L.get i).1 = 1 := by
      have hm : (L.get i).1 ∈ weights L :=
        Multiset.mem_coe.mpr (List.mem_map_of_mem (f := Prod.fst) (L.get_mem i))
      rw [hw] at hm
      exact (Multiset.mem_replicate.mp hm).2
    have he : field L (π x) = degree A x := by
      unfold field
      conv_lhs => arg 1; arg 2; rw [← List.ofFn_get L]
      rw [List.map_ofFn, List.sum_ofFn]
      simp only [Function.comp_apply, h1, Nat.cast_one, one_mul]
      rfl
    exact he ▸ hp (π x)

end CubeParity
