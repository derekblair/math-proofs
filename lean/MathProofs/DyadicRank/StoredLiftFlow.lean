import MathProofs.DyadicRank.StoredReuseRound

/-! Tangents on arbitrary leaves, including zero-valued inputs.
A single reverse pass suffices for every choice of direction. -/
noncomputable section
namespace DyadicRank.StoredLift
open StoredBit StoredBit.Stream StoredUniform
variable {K : Type} [CommRing K]

def flow (d : ℕ → K) : Code K → ℕ → K
  | [] => fun _ => 0
  | u :: t =>
    let j := dst u (cursor t)
    let v := flow d t
    Function.update v j (match u with
      | .leaf _ _ => d j
      | .gate a => differential (values t) v (recOf a (cursor t)))

theorem flow_old {t : Code K} {j : ℕ} (hj : j ∈ live t) (u : Cmd K) (d : ℕ → K) :
    flow d (u :: t) j = flow d t j := Function.update_of_ne (old hj u) _ _

theorem flow_valid {t : Code K} (h : legal t) (d : ℕ → K) :
    Valid (values t) (flow d t) (leaves t) (records t) (live t) := by
  induction t with
  | nil => exact .nil
  | cons u t ih =>
    have hv := fun j (hj : j ∈ live t) => old_value hj u
    have hd := fun j (hj : j ∈ live t) => flow_old hj u d
    have hn : dst u (cursor t) ∉ live t := fun h' => old h' u rfl
    rw [live]
    cases u with
    | leaf g z => exact insert_leaf (Heap.extend_valid (ih h) hv hd) hn
    | gate a =>
      rw [legal] at h
      rw [records, leaves]
      refine Valid.cons (Heap.extend_valid (ih h.1) hv hd) h.2.1 h.2.2 hn ?_
      refine Eq.trans ?_ (Heap.differential_eq _ (hv _ h.2.1) (hv _ h.2.2)
        (hd _ h.2.1) (hd _ h.2.2)).symm
      simp only [flow, recOf, Function.update_self]

theorem flow_leaf (d : ℕ → K) {t : Code K} {j : ℕ} (hj : j ∈ leaves t) :
    flow d t j = d j := by
  induction t with
  | nil => simp [leaves] at hj
  | cons u t ih =>
    have aux (h : j ∈ leaves t) : flow d (u :: t) j = d j :=
      (flow_old (leaves_live h) u d).trans (ih h)
    cases u with
    | gate a => exact aux hj
    | leaf g z =>
      rw [leaves, Finset.mem_insert] at hj
      rcases hj with rfl | h
      · simp only [flow, dst, Function.update_self]
      · exact aux h

theorem flow_pair {t : Code K} {k : ℕ} (h : legal t) (hk : k ∈ live t) (d : ℕ → K) :
    pair (leaves t) d (sweep (values t) (records t) (seed k K)) = flow d t k := by
  refine Eq.trans ?_ (sweep_spec (flow_valid h d) hk)
  unfold pair
  refine Finset.sum_congr rfl fun j hi => ?_
  rw [flow_leaf d hi]

theorem skip_literals {q : ℕ} (p t : Code (ZMod q)) (d g : ℕ → ZMod q)
    (hd : ∀ j, cursor p ≤ j → d j = 0) :
    pair (leaves (t ++ p)) d g = pair (leaves p) d g := by
  induction t with
  | nil => rfl
  | cons u t ih =>
    cases u with
    | gate => exact ih
    | leaf gap z =>
      have hn : cursor (t ++ p) + gap ∉ leaves (t ++ p) := fun hj =>
        old (leaves_live hj) (.leaf gap z) rfl
      have hz := hd (cursor (t ++ p) + gap)
        ((StoredReuse.Machine.cursor_le p t).trans (Nat.le_add_right _ _))
      rw [List.cons_append,leaves,pair,Finset.sum_insert hn,hz,zero_mul,zero_add]
      exact ih

end DyadicRank.StoredLift
