import MathProofs.HasseJump.BagGuideSplit
import MathProofs.HasseJump.BagGuideDelete

/-! # Guess and search budgets of the guide tests

Count one query per admissible colouring and at most one residual search per
unit sent, plus one final search, up to the remaining budget. For the second
test count actual deletion-tree nodes over all guesses of protected marks.
These are combinatorial counts. They do not price graph operations or turn
the exhaustive cut enumerator into an implementation by flow.
-/

namespace HasseJump.Frontier.Detour.Guide
open Finset Detour

variable {n : ℕ} {G : Fin n → Fin n → Bool} {W U B : Area n} {t p : ℕ}

/-- The exact set of protected guesses. -/
def guesses (W : Area n) (t : ℕ) := W.powersetCard (2*t+1)

theorem guesses_le (W : Area n) (t : ℕ) : (guesses W t).card ≤ 2 ^ W.card := by
  rw [← card_powerset]
  apply card_le_card
  exact fun _ m => mem_powerset.mpr (mem_powersetCard.mp m).1

def secondSets (W : Area n) (t : ℕ) (find : Area n → Finder n) :=
  (guesses W t).biUnion fun Y => search (find Y) t ∅

variable {find : Area n → Finder n}

theorem secondSets_iff (good : ∀ Y ∈ guesses W t, Grows G Y p (find Y)) :
    (secondSets W t find).Nonempty ↔ Second G W t p := by
  constructor
  · rintro ⟨S, h⟩
    obtain ⟨Y, hy, m⟩ := mem_biUnion.mp h
    obtain ⟨sub, sz⟩ := mem_powersetCard.mp hy
    obtain ⟨sol, low⟩ := (good Y hy).sound m (by simp)
    exact ⟨Y, S, sub, sz, by simpa using low, sol⟩
  rintro ⟨Y, S, sub, sz, low, sol⟩
  have hy : Y ∈ guesses W t := mem_powersetCard.mpr ⟨sub, sz⟩
  obtain ⟨T, m, _⟩ := (good Y hy).complete sol t ∅ (empty_subset _) (by simpa using low) (by simp)
  exact ⟨T, mem_biUnion.mpr ⟨Y, hy, m⟩⟩

/-- Every returned first-test set meets the split budget. -/
theorem firstSets_budget (sym : ∀ x y, G x y = G y x) (inside : W ⊆ U)
    {S : Area n} (mem : S ∈ firstSets G U W t) :
    S ⊆ U ∧ S.card ≤ t ∧ ∀ v ∈ U \ S,
      (sideOf (induced G U) univ S v ∩ W).card ≤ 3*t := by
  obtain ⟨⟨Z,A⟩, q, m⟩ := mem_biUnion.mp mem
  obtain ⟨X, hx, rfl⟩ := mem_image.mp m
  obtain ⟨⟨hz, _⟩, sz, _⟩ := mem_queries.mp q
  obtain ⟨free, low, sep⟩ := mem_cutList.mp hx
  obtain ⟨eq, _, _, ab, sa, sb⟩ := query_split q rfl
  change X.card ≤ t - Z.card at low
  refine ⟨union_subset (hz.trans inside) (free.trans sdiff_subset),
    (card_union_le Z X).trans (by omega), ?_⟩
  intro v hv
  exact First.set_budget (induced_sym sym) eq ab sa sb sep
    (mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hv).2⟩)

/-- A returned second-test set may be restricted to U without changing the solution. -/
theorem secondSets_budget (inside : W ⊆ U) {S : Area n}
    (good : ∀ Y ∈ guesses W t, Grows (induced G U) Y p (find Y))
    (mem : S ∈ secondSets W t find) :
    (S ∩ U).card ≤ t ∧ ∃ Y ∈ guesses W t, Solution (induced G U) Y (S ∩ U) p := by
  obtain ⟨Y, hy, m⟩ := mem_biUnion.mp mem
  obtain ⟨sol, low⟩ := (good Y hy).sound m (by simp)
  have sz : S.card ≤ t := by simpa using low
  exact ⟨(card_le_card inter_subset_left).trans sz, Y, hy,
    Solution.interior ((mem_powersetCard.mp hy).1.trans inside) sol⟩

/-- A layout forces the exhaustive first search or the second deletion forest to succeed. -/
theorem sets_of_layout {L : Finset (Area n)}
    (layout : Select.Layout G t L U) (blocks : ∀ C ∈ L, C.card ≤ p)
    (inside : W ⊆ U) (marks : W.card = 4*t+1)
    (good : ∀ Y ∈ guesses W t, Grows (induced G U) Y p (find Y)) :
    (firstSets G U W t).Nonempty ∨ (secondSets W t find).Nonempty := by
  rw [firstSets_iff, secondSets_iff good]
  exact Layout.tests layout blocks inside marks

def trials (W : Area n) (t : ℕ) :=
  ∑ c ∈ queries W t, (t - c.1.card + 1)

theorem trials_le (W : Area n) (t : ℕ) : trials W t ≤ 3 ^ W.card * (t+1) := by
  calc
    _ ≤ ∑ _c ∈ queries W t, (t+1) := sum_le_sum fun _ _ => Nat.add_le_add_right (Nat.sub_le _ _) _
    _ = (queries W t).card * (t+1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (queries_le W t)

def forestVisits (W : Area n) (t : ℕ) (find : Area n → Finder n) :=
  ∑ Y ∈ guesses W t, visits (find Y) t ∅

theorem forestVisits_le (good : ∀ Y ∈ guesses W t, Grows G Y p (find Y)) :
    forestVisits W t find ≤ 2 ^ W.card * ((t+1)*(p+1)^t) := by
  calc
    _ ≤ ∑ _Y ∈ guesses W t, (t+1)*(p+1)^t :=
      sum_le_sum fun Y h => (good Y h).visits _ _
    _ = (guesses W t).card * ((t+1)*(p+1)^t) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (guesses_le W t)

def perSplit (t p : ℕ) := 3^(4*t+1)*(t+1) + 2^(4*t+1)*((t+1)*(p+1)^t)

/-- Charge every split for the whole first budget and the entire second forest,
even if a successful test would stop earlier. -/
noncomputable def Call.work : {G : Fin n → Fin n → Bool} → {U B : Area n} →
    Call t p G U B → ℕ
  | _, _, _, .single _ => 0
  | G, _, _, .split _ W _ _ _ _ _ _ _ comps _ _ _ _ kids =>
    (trials W t + forestVisits W t (fun Y => deleteFind G Y p)) +
      ∑ E ∈ comps.attach, (kids E.1 E.2).work

theorem Call.work_le (c : Call t p G U B) (sym : ∀ x y, G x y = G y x) (pos : 0 < p) :
    c.work ≤ c.count * perSplit t p := by
  induction c with
  | single _ => simp [work, count]
  | @split G U B big W S pad marks inside test size insideS comps apart shape within fits kids ih =>
    rw [work, count, add_mul, one_mul, sum_mul]
    apply Nat.add_le_add
    · have forest := forestVisits_le (G := G) (W := W) (t := t)
        (find := fun Y => deleteFind G Y p) (fun _ _ => deleteFind_grows sym pos)
      have bound := Nat.add_le_add (trials_le W t) forest
      rw [marks] at bound
      exact bound
    exact sum_le_sum fun E _ => ih E.1 E.2 (induced_sym sym)

theorem Call.work_root (c : Call t p G univ ∅) (sym : ∀ x y, G x y = G y x) (pos : 0 < p) :
    c.work ≤ n * perSplit t p := by
  have low := c.bound (empty_subset _) (by simp)
  simp only [sdiff_empty, card_univ, Fintype.card_fin] at low
  exact (c.work_le sym pos).trans (Nat.mul_le_mul_right _ low)

end HasseJump.Frontier.Detour.Guide
