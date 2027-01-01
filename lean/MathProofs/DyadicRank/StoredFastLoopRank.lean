import MathProofs.DyadicRank.StoredFastLoopMergeRank
import MathProofs.DyadicRank.StoredFastLoopSiblings
import MathProofs.DyadicRank.StoredFastLoopPeak

/-! The selector runs on the ordered simple rows alone. Bound both
orientations of every generated batch by the ordinary rational
sibling-cut promise on the same ordered adjacency matrix. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot
variable {q n d r : ℕ} {N : Rows} {xs ys : List (Fin n)}

theorem direction (q : ℕ) [Fact q.Prime] (h : ℕ) (hx : Interval xs) (hy : Interval ys)
    (hn : simple N (pos xs)) :
    (merge N (pick q) (span (pos ys)) h (pos xs)).peak ≤
      (cut (host n N) xs.toFinset ys.toFinset).rank := by
  have hd : (pos xs).Nodup := by
    obtain ⟨_,he,_⟩ := hx
    rw [he]
    exact List.nodup_range'
  rw [(merge_rank (q := q) hd hn hy.shore.1 h).2]
  exact (modular_le ..).trans (rational_le _ _ hy)

theorem tree_rank (q : ℕ) [Fact q.Prime] (h : ℕ) (hx : Interval xs) (hn : simple N (pos xs))
    (hb : DyadicRank.bounded (host n N) r d xs) :
    (tree N (pick q) h d (pos xs)).peak ≤ r := by
  induction d generalizing xs with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    rw [tree]
    split
    · exact Nat.zero_le _
    · rename_i hsize
      have hs : 1 < xs.length := by simp [pos] at hsize; omega
      obtain ⟨ha,hb,hl,hr⟩ := hb hs
      obtain ⟨hx,hy⟩ := hx.split
      have h₁ : simple N (pos (DyadicRank.left xs)) := by
        rw [pos_left]
        exact fun x h => hn x (List.take_subset _ _ h)
      have h₂ : simple N (pos (DyadicRank.right xs)) := by
        rw [pos_right]
        exact fun x h => hn x (List.drop_subset _ _ h)
      rw [← pos_left, ← pos_right]
      exact max_le (max_le ((direction q h hx hy h₁).trans ha)
        ((direction q h hy hx h₂).trans hb)) (max_le (ih hx h₁ hl) (ih hy h₂ hr))

def Siblings (n : ℕ) (N : Rows) (r : ℕ) :=
  DyadicRank.bounded (host n N) r (Nat.clog 2 n) (List.finRange n)

theorem generated_le (q : ℕ) [Fact q.Prime] (hn : simple N (List.range n))
    (hb : Siblings n N r) : (generate n N (pick q)).peak ≤ r := by
  have ht := tree_rank q (Nat.clog 2 n) (interval_all n) (by rwa [pos_finRange]) hb
  rw [pos_finRange] at ht
  exact ht

theorem observed_le (q : ℕ) [Fact q.Prime] (hr : 1 ≤ r) (hn : simple N (List.range n))
    (hb : Siblings n N r) : observed n q N ≤ r :=
  max_le hr (generated_le q hn hb)

theorem peak_le (hr : 1 ≤ r) (hn : simple N (List.range n)) (hb : Siblings n N r)
    {qs : List ℕ} (hq : ∀ q ∈ qs, Nat.Prime q) : peak n N qs ≤ r := by
  induction qs with
  | nil => exact hr
  | cons q qs ih =>
    haveI : Fact q.Prime := ⟨hq q List.mem_cons_self⟩
    exact max_le (observed_le q hr hn hb) (ih fun j hj => hq j (List.mem_cons_of_mem _ hj))

end DyadicRank.StoredBit.FastLoop.Pivot
