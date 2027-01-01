import MathProofs.DyadicRank.StoredFastLoopBasis
import MathProofs.DyadicRank.StoredFastLoopSelect

/-! A merge sees only the two selected lists. They span the parent
panel together. Every peak in a source recursion is attained at its
root, regardless of the depth at which splitting stops. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot
variable {q n : ℕ} [Fact q.Prime] {N : Rows} {xs ys : List ℕ} {t : Shore}

theorem picked (hd : xs.Nodup) (hn : simple N xs) (ht : t.2 ≤ n) :
    Basis (ZMod q) n N t xs (pick q t xs (keys N t xs)) :=
  basis_of hd (pick_selects q t xs _) (from_keys q hd hn ht)

def Exact (q n : ℕ) [Fact q.Prime] (N : Rows) (t : Shore) (xs : List ℕ) (u : Run) :=
  Basis (ZMod q) n N t xs u.chosen ∧ u.peak = (panel (ZMod q) n N t xs).rank

theorem emit_exact (hd : ys.Nodup) (hn : simple N xs) (ht : t.2 ≤ n) (hs : ys ⊆ xs)
    (hm : rows (ZMod q) n N t ys = rows (ZMod q) n N t xs)
    {p : ℕ} (hp : p ≤ (panel (ZMod q) n N t xs).rank) (f : ℕ → Level) :
    Exact q n N t xs (issue N (pick q) t ys p f) := by
  have hb := picked (q := q) hd (fun x h => hn x (hs h)) ht
  have he := hb.size.trans (rank_eq hm)
  exact ⟨⟨fun _ h => hs (hb.subset h),hb.distinct,hb.same.trans hm,he⟩,
    (congrArg (fun k => max k p) he).trans (max_eq_left hp)⟩

theorem merge_rank (hd : xs.Nodup) (hn : simple N xs) (ht : t.2 ≤ n) (d : ℕ) :
    Exact q n N t xs (merge N (pick q) t d xs) := by
  have base (us : List ℕ) (hu : us.Nodup) (hs : simple N us) :
      Exact q n N t us (leaf N (pick q) t us) :=
    emit_exact hu hs ht (List.Subset.refl _) rfl (Nat.zero_le _) _
  induction d generalizing xs with
  | zero => exact base xs hd hn
  | succ d ih =>
    rw [merge]
    split
    · exact base xs hd hn
    · have hl : left xs ⊆ xs := List.take_subset _ _
      have hr : right xs ⊆ xs := List.drop_subset _ _
      obtain ⟨ha,hb,hab⟩ := List.nodup_append'.mp (show (left xs ++ right xs).Nodup by
        rwa [halves])
      obtain ⟨a,pa⟩ := ih ha (fun x h => hn x (hl h))
      obtain ⟨b,pb⟩ := ih hb (fun x h => hn x (hr h))
      refine emit_exact ?_ hn ht ?_ ?_ ?_ _
      · exact List.nodup_append'.mpr ⟨a.distinct,b.distinct,
          fun _ hx hy => hab (a.subset hx) (b.subset hy)⟩
      · intro x hx
        exact (List.mem_append.mp hx).elim (fun h => hl (a.subset h)) (fun h => hr (b.subset h))
      · rw [rows_join,a.same,b.same,← rows_join,halves]
      · rw [pa,pb]
        exact max_le (rank_le hl) (rank_le hr)

end DyadicRank.StoredBit.FastLoop.Pivot
