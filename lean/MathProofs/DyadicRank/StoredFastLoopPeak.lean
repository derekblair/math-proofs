import MathProofs.DyadicRank.StoredFastLoopSelect

/-! The observed maximum across the actual screened list is positive
even for an empty list. It fits the universal cursor calculation. -/
namespace DyadicRank.StoredBit.FastLoop
variable {N : Rows} {pick : Pick} {xs : List ℕ}

theorem peak_merge (hs : selects pick) (t : Shore) (d : ℕ) :
    let z := merge N pick t d xs
    z.chosen.length ≤ xs.length ∧ z.peak ≤ xs.length := by
  have base (ys : List ℕ) :
      (leaf N pick t ys).chosen.length ≤ ys.length ∧ (leaf N pick t ys).peak ≤ ys.length := by
    have h := (hs.smaller_pool N t ys (inspect N t ys.length ys 0).keys).1
    exact ⟨h,max_le h (Nat.zero_le _)⟩
  induction d generalizing xs with
  | zero => exact base xs
  | succ d ih =>
    rw [merge]
    split
    · exact base _
    · let a := merge N pick t d (left xs)
      let b := merge N pick t d (right xs)
      let ys := a.chosen ++ b.chosen
      obtain ⟨ha,hpa⟩ := ih (xs := left xs)
      obtain ⟨hb,hpb⟩ := ih (xs := right xs)
      have hl : (left xs).length + (right xs).length = xs.length := by
        rw [← List.length_append, halves]
      have hu : ys.length ≤ xs.length := by
        rw [show ys = a.chosen ++ b.chosen from rfl,List.length_append]
        exact (Nat.add_le_add ha hb).trans_eq hl
      have h := (hs.smaller_pool N t ys (inspect N t ys.length ys 0).keys).1.trans hu
      exact ⟨h, max_le h (max_le (hpa.trans (by omega)) (hpb.trans (by omega)))⟩

theorem peak_tree (hs : selects pick) (h d : ℕ) :
    (tree N pick h d xs).peak ≤ xs.length := by
  induction d generalizing xs with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    rw [tree]
    split
    · exact Nat.zero_le _
    · have hl : (left xs).length + (right xs).length = xs.length := by
        rw [← List.length_append,halves]
      have a : (left xs).length ≤ xs.length := by omega
      have b : (right xs).length ≤ xs.length := by omega
      exact max_le (max_le ((peak_merge hs _ h).2.trans a) ((peak_merge hs _ h).2.trans b))
        (max_le ((ih (xs := left xs)).trans a) ((ih (xs := right xs)).trans b))

def peak (n : ℕ) (N : Rows) : List ℕ → ℕ
  | [] => 1
  | q :: qs => max (Pivot.observed n q N) (peak n N qs)

theorem peak_spec (n : ℕ) (N : Rows) (qs : List ℕ) :
    1 ≤ peak n N qs ∧ peak n N qs ≤ n+1 ∧
      ∀ q ∈ qs, Pivot.observed n q N ≤ peak n N qs := by
  induction qs with
  | nil => simp [peak]
  | cons q qs ih =>
    have hm : (generate n N (Pivot.pick q)).peak ≤ n :=
      (peak_tree (N := N) (xs := List.range n) (Pivot.pick_selects q)
        (Nat.clog 2 n) (Nat.clog 2 n)).trans_eq List.length_range
    have hx : Pivot.observed n q N ≤ n+1 :=
      max_le (by omega) (hm.trans (Nat.le_succ _))
    rw [peak]
    refine ⟨ih.1.trans (le_max_right ..),max_le hx ih.2.1,fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact le_max_left _ _
    · exact (ih.2.2 j hj).trans (le_max_right ..)

end DyadicRank.StoredBit.FastLoop
