import MathProofs.DyadicRank.StoredLookupSearch

/-! A support lookup is Boolean even if an input row repeats a
target. The remainder of the search key chooses the row position,
so a hit on a different position cannot change the result. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Lookup
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)

variable {a p base w n : ℕ} {b : Bank} {xs : List ℕ} {N : Rows} {t : Shore}

theorem inspect_hit (hp : p + xs.length ≤ a) (i : ℕ) (hi : i < xs.length) (j : ℕ) :
    j*a+(p+i) ∈ (inspect N t a xs p).keys ↔ hit t (N xs[i]) j := by
  induction xs generalizing p i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.length_cons] at hp hi
    have ha : p < a := by omega
    have ht : p+1+xs.length ≤ a := by omega
    simp only [inspect,List.mem_append,List.mem_map,List.mem_filter,decide_eq_true_eq]
    cases i with
    | zero =>
      simp only [Nat.add_zero,List.getElem_cons_zero]
      constructor
      · rintro (⟨y,hy,he⟩ | hk)
        · have hyj : y = j := same_column (by omega) ha ha (congrArg (· / a) he)
          exact hyj ▸ hy
        · have hl := (inspect_key t (le_max_left a t.2) (le_max_right a t.2) ht hk).2.2.2.1
          rw [hit_key_mod ha] at hl
          omega
      · exact fun h => Or.inl ⟨j,h,rfl⟩
    | succ i =>
      have hno : ¬ ∃ y, (y ∈ N x ∧ t.1 ≤ y ∧ y < t.2) ∧ y*a+p = j*a+(p+(i+1)) := by
        rintro ⟨y,_,he⟩
        have h := congrArg (· % a) he
        rw [hit_key_mod ha,hit_key_mod (show p+(i+1) < a by omega)] at h
        omega
      rw [or_iff_right hno,List.getElem_cons_succ,show p+(i+1) = p+1+i by omega]
      exact ih ht i (by omega)

theorem key_hit (i : Fin xs.length) (j : ℕ) :
    j*xs.length+i.val ∈ orderedKeys (keys N t xs) ↔ hit t (N (xs.get i)) j := by
  rw [orderedKeys,(List.mergeSort_perm ..).mem_iff]
  simpa only [keys,Nat.zero_add,List.get_eq_getElem] using
    inspect_hit (t := t) (N := N) (xs := xs) (a := xs.length) (p := 0)
      (by simp) i.val i.isLt j

theorem entry (q : ℕ) [hq : Fact q.Prime]
    (hp : Packed base w b (orderedKeys (keys N t xs))) (i : Fin xs.length) (j : Fin n) :
    (query base w (keys N t xs).length (j.val*xs.length+i.val) b).1 =
      (panel (ZMod q) n N t xs i j).val := by
  have hs : (orderedKeys (keys N t xs)).Pairwise (· ≤ ·) :=
    List.pairwise_mergeSort' (r := (· ≤ ·)) _
  have h := query_spec hp hs (j.val*xs.length+i.val)
  simp only [key_hit i j.val] at h
  rw [orderedKeys,List.length_mergeSort] at h
  rw [h]
  by_cases he : hit t (N xs[i.val]) j.val <;>
    simp [panel,StoredPivot.mat,supports,he,ZMod.val_one'' hq.out.ne_one]

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Lookup
