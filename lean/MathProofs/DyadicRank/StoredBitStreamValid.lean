import MathProofs.DyadicRank.StoredBitStream

/-! Move a fresh literal into the mathematical input set while leaving
the physical order alone. In particular a leaf after the final gate
can itself be seeded. -/
namespace DyadicRank.StoredBit.Stream
open StoredUniform
variable {K : Type} [CommRing K]

theorem insert_leaf {v d : ℕ → K} {I S : Finset ℕ} {rs : List (Record K)}
    (h : Valid v d I rs S) {j : ℕ} (hj : j ∉ S) :
    Valid v d (insert j I) rs (insert j S) := by
  induction h with
  | nil => exact .nil
  | @cons rs s r h hx hy hr hd ih =>
    simp only [Finset.mem_insert, not_or] at hj
    rw [Finset.insert_comm]
    exact .cons (ih hj.2) (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy)
      (by simp [Ne.symm hj.1, hr]) hd

theorem valid {t : Code K} (h : legal t) (i : ℕ) :
    Valid (values t) (mark i t) (leaves t) (records t) (live t) := by
  induction t with
  | nil => exact .nil
  | cons u t ih =>
    have hv := fun j (hj : j ∈ live t) => old_value hj u
    have hd := fun j (hj : j ∈ live t) => old_mark hj u i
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
      simp only [mark, recOf, Function.update_self, diff]

theorem initial (i : ℕ) {t : Code K} {j : ℕ} (hj : j ∈ leaves t) :
    mark i t j = if j = i then values t j else 0 := by
  induction t with
  | nil => simp [leaves] at hj
  | cons u t ih =>
    have aux (h : j ∈ leaves t) :
        mark i (u :: t) j = if j = i then values (u :: t) j else 0 := by
      rw [old_mark (leaves_live h), old_value (leaves_live h), ih h]
    cases u with
    | gate a => exact aux hj
    | leaf g z =>
      rw [leaves, Finset.mem_insert] at hj
      rcases hj with rfl | h
      · simp only [mark, values, dst, Function.update_self, diff, eval]
      · exact aux h

theorem weighted {t : Code K} (h : legal t) {i k : ℕ} (hi : i ∈ leaves t) (hk : k ∈ live t) :
    values t i * sweep (values t) (records t) (seed k K) i = mark i t k :=
  pin (valid h i) hk hi (fun _ hj => initial i hj)

end DyadicRank.StoredBit.Stream
