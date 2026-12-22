import MathProofs.HasseStarForest.WindowOracle

namespace HasseStarForest.WindowOracle
open AnchorPartition OracleResidue
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [PartialOrder X]

def ends (m : Finset (X × X)) := m.image Prod.fst ∪ m.image Prod.snd

/-- Oriented residual covers with pairwise disjoint endpoints. -/
def Matching (s : Finset X) (m : Finset (X × X)) : Prop :=
  (∀ e ∈ m, e.1 ⋖ e.2 ∧ e.1 ∉ s ∧ e.2 ∉ s) ∧
  (m : Set (X × X)).Pairwise fun e f => Disjoint ({e.1, e.2} : Finset X) {f.1, f.2}

set_option maxHeartbeats 1400000 in
theorem matching_cover (s : Finset X) (b : ℕ)
    (bound : ∀ m, Matching s m → m.card ≤ b) :
    ∃ t : Finset X, s ⊆ t ∧ t.card ≤ s.card + 2 * b ∧
      ∀ x y, x ⋖ y → x ∈ t ∨ y ∈ t := by
  let ms := Finset.univ.filter (Matching s)
  have h : ms.Nonempty := ⟨∅, by simp [ms, Matching]⟩
  obtain ⟨m, hm, maxm⟩ := ms.exists_max_image Finset.card h
  have ok := (Finset.mem_filter.mp hm).2
  let t := s ∪ ends m
  have size : (ends m).card ≤ b + b :=
    (Finset.card_union_le (m.image Prod.fst) (m.image Prod.snd)).trans (Nat.add_le_add
      (Finset.card_image_le.trans (bound m ok)) (Finset.card_image_le.trans (bound m ok)))
  refine ⟨t, Finset.subset_union_left, (Finset.card_union_le s (ends m)).trans
    (Nat.add_le_add_left (by rw [two_mul]; exact size) _), ?_⟩
  intro x y hxy
  by_contra! hn
  have hx := hn.1
  have hy := hn.2
  have left (e : X × X) (he : e ∈ m) : e.1 ∈ t :=
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
  have right (e : X × X) (he : e ∈ m) : e.2 ∈ t :=
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
  have fresh : (x,y) ∉ m := fun he => hx (left _ he)
  have sep (e : X × X) (he : e ∈ m) : Disjoint ({x,y} : Finset X) {e.1,e.2} := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    have ht : z ∈ t := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
      rcases hz' with rfl | rfl
      · exact left e he
      · exact right e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx ht
    · exact hy ht
  have larger : Matching s (insert (x,y) m) := by
    constructor
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact ⟨hxy, fun h => hx (Finset.mem_union_left _ h),
          fun h => hy (Finset.mem_union_left _ h)⟩
      exact ok.1 e he
    · intro e he f hf ne
      rcases Finset.mem_insert.mp he with rfl | he <;>
        rcases Finset.mem_insert.mp hf with rfl | hf
      · exact (ne rfl).elim
      · exact sep f hf
      · exact (sep e he).symm
      · exact ok.2 he hf ne
  have bad := maxm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, larger⟩)
  rw [Finset.card_insert_of_notMem fresh] at bad
  exact Nat.not_succ_le_self _ bad

def answers {A : Type*} [Fintype A] (a : A ↪ X) : ℕ :=
  ∑ g : Label A, if valid a g then Nat.card (LinearExtensions (Query a) (rel a g)) else 0

theorem answers_eq {A : Type*} [Fintype A] (a : A ↪ X)
    (hc : ∀ x y, x ⋖ y → x ∈ Set.range a ∨ y ∈ Set.range a) :
    Nat.card (LinearExtensions X (· ≤ ·)) = answers a := count_oracles a hc

theorem matching_oracles (s : Finset X) (b : ℕ)
    (bound : ∀ m, Matching s m → m.card ≤ b) :
    ∃ t : Finset X, s ⊆ t ∧ t.card ≤ s.card + 2 * b ∧
      Nat.card (LinearExtensions X (· ≤ ·)) =
        answers (inclusion t) := by
  obtain ⟨t, ht, hs, hc⟩ := matching_cover s b bound
  refine ⟨t, ht, hs, answers_eq (inclusion t) ?_⟩
  intro x y h
  exact (hc x y h).imp (fun hx => ⟨⟨x,hx⟩, rfl⟩) (fun hy => ⟨⟨y,hy⟩, rfl⟩)

end
end HasseStarForest.WindowOracle
