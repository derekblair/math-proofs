import MathProofs.Erdos151.RamseySevenCover

/-! Remove the second ordering of each distinct pair from the remaining tests. -/
namespace Erdos151

section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

local instance Cnt.decRepeated37 (ts : List ℕ) : Decidable (Cnt.Repeated37 ts) := by
  unfold Cnt.Repeated37
  infer_instance

local instance Cnt.decDistinct37 (ts : List ℕ) : Decidable (Cnt.Distinct37 ts) := by
  unfold Cnt.Distinct37
  infer_instance

local instance Cnt.decTopPairs (ts : List ℕ) : Decidable (Cnt.TopPairs ts) := by
  unfold Cnt.TopPairs
  infer_instance

local instance Cnt.decLowerPairs0 (ts : List ℕ) : Decidable (Cnt.LowerPairs0 ts) := by
  unfold Cnt.LowerPairs0
  infer_instance

local instance Cnt.decLowerPairs1 (ts : List ℕ) : Decidable (Cnt.LowerPairs1 ts) := by
  unfold Cnt.LowerPairs1
  infer_instance

local instance Cnt.decLowerPairs2 (ts : List ℕ) : Decidable (Cnt.LowerPairs2 ts) := by
  unfold Cnt.LowerPairs2
  infer_instance

local instance Cnt.decFourPairs (ts : List ℕ) : Decidable (Cnt.FourPairs ts) := by
  unfold Cnt.FourPairs
  infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
/-- The pair tables exhaust the unordered choices at the two vectors with four fours. -/
theorem Cnt.four_pairs_complete :
    ∀ a ∈ Prof.masks.drop 15, ∀ b ∈ Prof.masks.drop 15, a ≤ b →
      Cnt.Repeated37 [a,b] ∨ Cnt.Distinct37 [a,b] ∨ Cnt.FourPairs [a,b] := by
  decide +kernel

end

/-- No coverage input is needed at 444421 or 444430. -/
theorem Cnt.four_equal_group {v ts : List ℕ}
    (hv : v = [4,4,4,4,2,1] ∨ v = [4,4,4,4,3,0])
    (he : Cnt.ExcessTwo ts) (i : Fin 6) : Cnt.Group 262 7 (Cnt.seven i) v ts := by
  have hs : Cnt.DistinctSizes37 v := .inr (.inr (.inr hv))
  rcases he with ⟨c, hc, rfl⟩ | ⟨c, d, hc, hd, rfl⟩
  · have quad : ∀ u : Finset (Fin 6), u.card = 4 → Cnt.Quad37 [Finset.mask u] := by
      unfold Cnt.Quad37
      decide +kernel
    exact (quad c hc).group (.inr hs) i
  have mem : ∀ u : Finset (Fin 6), u.card = 3 → Finset.mask u ∈ Prof.masks.drop 15 := by
    intro u hu
    rw [Prof.masks_eq, ← List.map_drop]
    exact List.mem_map_of_mem (Cnt.mem_triples u hu)
  have ordered : ∀ a ∈ Prof.masks.drop 15, ∀ b ∈ Prof.masks.drop 15, a ≤ b →
      Cnt.Group 262 7 (Cnt.seven i) v [a,b] := by
    intro a ha b hb hab
    apply Cnt.Checked37.group
    rcases Cnt.four_pairs_complete a ha b hb hab with h | h | h
    · exact .inr ⟨.inr hs, .inr (.inl h)⟩
    · exact .inr ⟨.inr hs, .inr (.inr ⟨hs, h⟩)⟩
    · exact .inl ⟨[a,b], .refl _, .inr ⟨hv, h⟩⟩
  rcases le_total (Finset.mask c) (Finset.mask d) with h | h
  · exact ordered _ (mem c hc) _ (mem d hd) h
  · exact (ordered _ (mem d hd) _ (mem c hc) h).perm (List.Perm.swap _ _ [])

/-- Check a pair only in nondecreasing mask order. -/
def Cnt.OrderedRemaining37 : Prop :=
  ∀ v ∈ Vec.sorted 19, ∀ i ts, Cnt.ExcessTwo ts → ts.Pairwise (· ≤ ·) →
    ¬ Cnt.Checked37 v ts → Cnt.Group 262 7 (Cnt.seven i) v ts

theorem Cnt.OrderedRemaining37.remaining (h : Cnt.OrderedRemaining37) : Cnt.Remaining37 := by
  intro v hv i ts he hn
  rcases he with ⟨c, hc, rfl⟩ | ⟨c, d, hc, hd, rfl⟩
  · exact h v hv i _ (.inl ⟨c, hc, rfl⟩) (by simp) hn
  rcases le_total (Finset.mask c) (Finset.mask d) with le | le
  · exact h v hv i _ (.inr ⟨c, d, hc, hd, rfl⟩) (by simp [le]) hn
  apply Cnt.Group.perm (ts := [Finset.mask d, Finset.mask c]) _ (List.Perm.swap _ _ [])
  by_cases checked : Cnt.Checked37 v [Finset.mask d, Finset.mask c]
  · exact checked.group i
  · exact h v hv i _ (.inr ⟨d, c, hd, hc, rfl⟩) (by simp [le]) checked

end Erdos151
