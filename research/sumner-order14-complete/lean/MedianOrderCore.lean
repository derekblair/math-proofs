import MedianFeedbackLocal
import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

namespace SumnerMedian

variable {V : Type*}

/-- Every finite list can be rearranged to maximize the forward score. -/
theorem exists_median (arc : V → V → Bool) (l : List V) :
    ∃ t, l.Perm t ∧ ∀ u, t.Perm u → score arc u ≤ score arc t := by
  classical
  let all := l.permutations.toFinset
  have hh : l ∈ all := List.mem_toFinset.mpr (List.mem_permutations.mpr (List.Perm.refl l))
  obtain ⟨t, ht, top⟩ := Finset.exists_max_image all (score arc) ⟨l, hh⟩
  have htl : t.Perm l := List.mem_permutations.mp (List.mem_toFinset.mp ht)
  refine ⟨t, htl.symm, ?_⟩
  intro u hu
  exact top u (List.mem_toFinset.mpr (List.mem_permutations.mpr (hu.symm.trans htl)))

theorem vs_append (arc : V → V → Bool) (v : V) (a b : List V) :
    vs arc v (a ++ b) = vs arc v a + vs arc v b := by
  simp [vs, List.map_append]

theorem sv_append (arc : V → V → Bool) (a b : List V) (v : V) :
    sv arc (a ++ b) v = sv arc a v + sv arc b v := by
  simp [sv, List.map_append]

/-- Right-exterior capacity with exact subtraction of the already visible central positions. -/
theorem hostRightBudget (arc : V → V → Bool) (a central outer b : List V) (v : V)
    (orient : ∀ x ∈ central ++ outer, arc x v = !(arc v x))
    (opt : ∀ u, (a ++ (v :: (central ++ outer)) ++ b).Perm u →
      score arc u ≤ score arc (a ++ (v :: (central ++ outer)) ++ b))
    (used need : Nat)
    (budget : 2 * (used + need + vs arc v central) ≤ outer.length + central.length + 1) :
    used + need ≤ vs arc v outer := by
  have h := hostFirstFeedback arc a (central ++ outer) b v orient opt
  rw [List.length_append, vs_append] at h
  omega

/-- The dual left-exterior capacity, counting backward eligible arcs. -/
theorem hostLeftBudget (arc : V → V → Bool) (a outer central b : List V) (v : V)
    (orient : ∀ x ∈ outer ++ central, arc x v = !(arc v x))
    (opt : ∀ u, (a ++ ((outer ++ central) ++ [v]) ++ b).Perm u →
      score arc u ≤ score arc (a ++ ((outer ++ central) ++ [v]) ++ b))
    (used need : Nat)
    (budget : 2 * (used + need + sv arc central v) ≤ outer.length + central.length + 1) :
    used + need ≤ sv arc outer v := by
  have h := hostLastFeedback arc a (outer ++ central) b v orient opt
  rw [List.length_append, sv_append] at h
  omega

/-- Consecutive positions form a directed path in any median order. -/
theorem hostAdjacentArc (arc : V → V → Bool) (a b : List V) (v w : V)
    (orient : arc w v = !(arc v w))
    (opt : ∀ u, (a ++ (v :: [w]) ++ b).Perm u →
      score arc u ≤ score arc (a ++ (v :: [w]) ++ b)) : arc v w = true := by
  have h := hostFirstFeedback arc a [w] b v (by simpa using orient) opt
  cases e : arc v w <;> simp [e, vs, one] at h ⊢

theorem filter_forward_length (arc : V → V → Bool) (v : V) (l : List V) :
    (l.filter (arc v)).length = vs arc v l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have h : vs arc v (x :: xs) = one (arc v x) + vs arc v xs := rfl
    rw [h]
    cases e : arc v x <;> simp [e, one, ih, Nat.add_comm]

theorem filter_backward_length (arc : V → V → Bool) (v : V) (l : List V) :
    (l.filter (fun x => arc x v)).length = sv arc l v := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have h : sv arc (x :: xs) v = one (arc x v) + sv arc xs v := rfl
    rw [h]
    cases e : arc x v <;> simp [e, one, ih, Nat.add_comm]

theorem forwardPoolCard [DecidableEq V] (arc : V → V → Bool) (v : V)
    (l : List V) (hn : l.Nodup) :
    (l.filter (arc v)).toFinset.card = vs arc v l := by
  rw [List.toFinset_card_of_nodup (List.Nodup.filter _ hn), filter_forward_length]

theorem backwardPoolCard [DecidableEq V] (arc : V → V → Bool) (v : V)
    (l : List V) (hn : l.Nodup) :
    (l.filter (fun x => arc x v)).toFinset.card = sv arc l v := by
  rw [List.toFinset_card_of_nodup (List.Nodup.filter _ hn), filter_backward_length]

#print axioms hostAdjacentArc
#print axioms forwardPoolCard
#print axioms backwardPoolCard
#print axioms exists_median
#print axioms hostRightBudget
#print axioms hostLeftBudget
end SumnerMedian
