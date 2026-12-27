import MathProofs.DyadicRank.FormulaSum

/-! Parametric reverse seeds for a sum of formulas. Each segment starts
with the accumulated input adjoints and one output seed. No adjoint of a
scratch register survives, even when the primal scratch starts dirty. -/
namespace DyadicRank.Tape
variable {I R : Type} [DecidableEq I] [CommRing R] [Fintype I]

/-- At a cut, the old frames already transpose the initial direction
to the current one. One more frame transports this invariant. -/
theorem transpose_stack (ps : Code I) (x v w : I → R) (t : List (Frame I R))
    (ht : ∀ u c, dot w (backward t (u,c)).1 = dot v u) (u : I → R) (c : ℕ) :
    dot w (backward (forward ps x t).2 (u,c)).1 =
      dot (fun j => (run ps (jet x v) j).snd) u := by
  induction ps generalizing x v t with
  | nil => exact ht u c
  | cons head ps ih =>
    obtain ⟨j,g⟩ := head
    rw [forward,run,update_jet]
    apply ih
    intro a d
    rw [backward,ht,local_pull,transpose_step]

namespace Formula
open TrivSqZeroExt
variable {k : ℕ}

def seeded (k : ℕ) (u : I → R) :=
  Function.update (initial k u) (slot I k 0) 1

theorem dot_seeded (v : File I k → R) (u : I → R) :
    dot v (seeded k u) = dot (fun i => v (.inl i)) u + v (slot I k 0) := by
  have h (j : File I k) :
      v j * seeded k u j = v j * initial k u j + if j = slot I k 0 then v j else 0 := by
    by_cases hj : j = slot I k 0
    · subst j
      simp [seeded,initial,slot]
    · simp [seeded,hj]
  simp only [dot,h,Finset.sum_add_distrib,Fintype.sum_ite_eq']
  congr 1
  rw [Fintype.sum_sum_type]
  simp [initial]

def reversePart (a : Formula I) (x : File I k → R) (u : I → R) :=
  (backward (forward (emit k a 0) x []).2 (seeded k u,0)).1

theorem part_dot (a : Formula I) (ha : a.peak ≤ k) (x v : File I k → R) (u : I → R) :
    dot v (reversePart a x u) =
      dot (fun i => v (.inl i)) u + (value (fun i => jet x v (.inl i)) a).snd := by
  have he := emit_spec k a 0 (jet x v) ((Nat.zero_add _).trans_le ha)
  unfold reversePart
  rw [transpose_stack _ _ v v [] (fun _ _ => rfl),dot_seeded,he.1]
  exact congrArg (· + (value (fun i => jet x v (.inl i)) a).snd)
    (congrArg (fun z : I → DualNumber R => dot (fun i => (z i).snd) u) (funext he.2.1))

omit [DecidableEq I] [Fintype I] in
theorem flat_direction (a : Formula I) (x : I → R) :
    (value (jet x (fun _ => 0)) a).snd = 0 := by
  induction a with
  | lit z => simp only [value,snd_intCast]
  | leaf i => rfl
  | node m a b ha hb =>
    cases m <;> simp [value,DualNumber.snd_mul,ha,hb]

/-- Perturb a single scratch register. Neither the output nor the input
projections depend on the old value of that register. -/
theorem part_clear (a : Formula I) (ha : a.peak ≤ k) (x : File I k → R) (u : I → R)
    (s : Fin (k+1)) : reversePart a x u (.inr s) = 0 := by
  let v := fun j : File I k => if j = .inr s then (1 : R) else 0
  have hz : (fun i => jet x v (.inl i)) = jet (fun i => x (.inl i)) (fun _ => 0) := by
    funext i
    apply TrivSqZeroExt.ext
    · rfl
    · change v (.inl i) = 0
      simp [v]
  have h := part_dot a ha x v u
  rw [hz,flat_direction] at h
  simpa [dot,v,ite_mul] using h

theorem part_entry (a : Formula I) (ha : a.peak ≤ k) (x : File I k → R) (u : I → R)
    (i : I) :
    let y := fun j => x (.inl j)
    y i * reversePart a x u (.inl i) = y i * u i + (value (jet y (mark y i)) a).snd := by
  let y := fun j => x (.inl j)
  have hz : (fun j => jet x (mark x (.inl i)) (.inl j)) = jet y (mark y i) := by
    funext j
    apply TrivSqZeroExt.ext
    · rfl
    · change mark x (.inl i) (.inl j) = mark y i j
      simp [mark,y]
  have h := part_dot a ha x (mark x (.inl i)) u
  rw [hz] at h
  simpa [dot,mark,ite_mul,y] using h

end Formula
end DyadicRank.Tape
