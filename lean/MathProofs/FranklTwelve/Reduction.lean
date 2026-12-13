import MathProofs.FranklTwelve.Pairs
import MathProofs.FranklHeightSix.Main

/-!
# A smaller remaining statement for the twelve-element theorem

The proof of the height-six headline does not use this reduction. Here height ten
is automatic for a possible counterexample on twelve points. Remove the empty set,
minimize the number of remaining members, and use the independent eleven-element
theorem and the weighted five-set exclusions.
-/

namespace FranklHeightSix

open Finset

variable {F : Finset (Finset ℕ)} {h : ℕ}

namespace VZ

/-- Minimize at a prescribed height over all finite grounds, as in the headline. -/
theorem minimum_below (hc : Counterexample h F) :
    ∃ G : Finset (Finset ℕ), IsMinimum h G ∧ G.card ≤ F.card := by
  classical
  have hex : ∃ m, ∃ G : Finset (Finset ℕ), Counterexample h G ∧ G.card = m :=
    ⟨_, F, hc, rfl⟩
  have hgr : ∃ n, ∃ G : Finset (Finset ℕ), Counterexample h G ∧
      G.card = Nat.find hex ∧ (ground G).card = n := by
    obtain ⟨G, hg, hm⟩ := Nat.find_spec hex
    exact ⟨_, G, hg, hm, rfl⟩
  obtain ⟨G, hg, hm, hn⟩ := Nat.find_spec hgr
  have hmin : ∀ D : Finset (Finset ℕ), Counterexample h D → G.card ≤ D.card := by
    intro D hd
    rw [hm]
    exact Nat.find_min' hex ⟨D, hd, rfl⟩
  refine ⟨G, ⟨hg, hmin, ?_⟩, hmin F hc⟩
  intro D hd he
  rw [hn]
  exact Nat.find_min' hgr ⟨D, hd, he.trans hm, rfl⟩

theorem lower_bounds (hc : Counterexample h F) :
    46 ≤ F.card ∧ (HeightLE F 6 → 58 ≤ F.card) := by
  constructor
  · obtain ⟨G, hg, hl⟩ := minimum_below hc
    have := hg.counterexample.twelve_le_ground
    have := hg.tian_bound
    omega
  · intro h6
    obtain ⟨G, hg, hl⟩ := minimum_below (show Counterexample 6 F from
      ⟨hc.nonempty, hc.members, hc.closed, h6, hc.noMajority⟩)
    have := hg.counterexample.twelve_le_ground
    have := headline G hg
    omega

/-- Deleting a point must identify two members, or we would have a smaller ground. -/
theorem collision (hc : Counterexample h F) (hn : (ground F).card = 12)
    (x : ℕ) (hx : x ∈ ground F) : ¬ Set.InjOn (·.erase x) (F : Set (Finset ℕ)) := by
  intro hinj
  have hs : ({x} : Finset ℕ) ∉ F := fun hm => by
    have := hc.three_le_card hm
    simp at this
  have ht := (hc.image_erase hinj hs).twelve_le_ground
  rw [ground_image_erase, card_erase_of_mem hx, hn] at ht
  omega

/-- Restrict to an inclusion-minimal counterexample inside the given one. -/
theorem irreducible_below (hc : Counterexample h F) :
    ∃ G ⊆ F, Counterexample h G ∧
      ∀ D ⊆ G, D.Nonempty → UnionClosed D → D.card < G.card →
        ∃ x, D.card < 2 * freq D x := by
  classical
  let candidates := F.powerset.filter (Counterexample h)
  have hne : candidates.Nonempty :=
    ⟨F, mem_filter.2 ⟨mem_powerset.2 subset_rfl, hc⟩⟩
  obtain ⟨G, hG, hmin⟩ := exists_min_image candidates card hne
  obtain ⟨hs, hg⟩ := mem_filter.1 hG
  refine ⟨G, mem_powerset.1 hs, hg, ?_⟩
  intro D hd hdne hdcl hlt
  by_contra hno
  push Not at hno
  exact not_le.mpr hlt (hmin D (mem_filter.2
    ⟨mem_powerset.2 (hd.trans (mem_powerset.1 hs)), hdne, fun A ha => hg.members A (hd ha),
      hdcl, hg.height.mono hd, hno⟩))

end VZ

/-- The two open minimum sizes in the twelve-point problem, after deletion of ∅.
The families to exclude are inclusion-minimal, have an even number of members,
and every coordinate deletion causes a collision. -/
def TwelveResidual : Prop :=
  ∀ F : Finset (Finset ℕ), Counterexample 10 F → (ground F).card = 12 →
    VZ.HasPair F →
    46 ≤ F.card → (HeightLE F 6 → 58 ≤ F.card) → 2 * (F.card / 2) = F.card →
    (∀ x ∈ ground F, ¬ Set.InjOn (·.erase x) (F : Set (Finset ℕ))) →
    (∀ x, (F.filter (fun A => A.card = 3 ∧ x ∈ A)).card ≤ 2) →
    (∀ D ⊆ F, D.Nonempty → UnionClosed D → D.card < F.card →
      ∃ x, D.card < 2 * freq D x) → False

theorem franklTwelve_iff_residual : FranklTwelve ↔ TwelveResidual := by
  constructor
  · intro vz F hc hn
    have := hc.thirteen_le_ground vz
    omega
  intro residual G hcl hne hle
  by_contra hno
  push Not at hno
  let E := G.erase ∅
  have he : Counterexample E.card E := by
    refine ⟨?_, fun A hA => nonempty_iff_ne_empty.mpr (mem_erase.mp hA).1, ?_,
      fun C hC _ => card_le_card hC, ?_⟩
    · obtain ⟨A, hA, ha⟩ := hne
      exact ⟨A, mem_erase.mpr ⟨ha.ne_empty, hA⟩⟩
    · intro A hA B hB
      refine mem_erase.mpr ⟨?_, hcl _ (mem_of_mem_erase hA) _ (mem_of_mem_erase hB)⟩
      intro hab
      exact (mem_erase.mp hA).1 (subset_empty.mp (hab ▸ subset_union_left : A ⊆ ∅))
    · intro x
      have hm := freq_mono (erase_subset (∅ : Finset ℕ) G) x
      have hn := hno x
      have hl := card_le_card (show G ⊆ insert ∅ E from by
        intro A ha
        by_cases h : A = ∅
        · exact mem_insert.mpr (Or.inl h)
        · exact mem_insert_of_mem (mem_erase.mpr ⟨h, ha⟩))
      have := card_insert_le (∅ : Finset ℕ) E
      change freq E x ≤ _ at hm
      omega
  have hleE : (ground E).card ≤ 12 :=
    (card_le_card (biUnion_subset_biUnion_of_subset_left id (erase_subset ∅ G))).trans hle
  have h10 : Counterexample 10 E :=
    ⟨he.nonempty, he.members, he.closed,
      fun C hs hch => (he.heightLE_ground C hs hch).trans (by omega), he.noMajority⟩
  obtain ⟨F, hs, hc, hmin⟩ := VZ.irreducible_below h10
  have hn : (ground F).card = 12 := by
    have hsub : ground F ⊆ ground E := by
      intro x hx
      obtain ⟨A, ha, hx⟩ := mem_ground.mp hx
      exact mem_ground.mpr ⟨A, hs ha, hx⟩
    exact le_antisymm ((card_le_card hsub).trans hleE) hc.twelve_le_ground
  obtain ⟨hl, hl6⟩ := VZ.lower_bounds hc
  refine residual F hc hn (VZ.forced_pair hc hn) hl hl6 ?_ (VZ.collision hc hn)
    (hc.card_triples_le_two vaughanThree) hmin
  obtain ⟨A, ha, hm⟩ := exists_min_image F card hc.nonempty
  have hcard := card_erase_of_mem ha
  have huc : UnionClosed (F.erase A) := by
    intro X hx Y hy
    refine mem_erase.mpr ⟨?_, hc.closed _ (mem_of_mem_erase hx) _ (mem_of_mem_erase hy)⟩
    intro heq
    exact (mem_erase.mp hx).1 (eq_of_subset_of_card_le (heq ▸ subset_union_left)
      (hm X (mem_of_mem_erase hx)))
  obtain ⟨x, hx⟩ := hmin _ (erase_subset A F) (card_pos.mp (by omega)) huc (by omega)
  have := freq_mono (erase_subset A F) x
  have := hc.noMajority x
  omega

end FranklHeightSix
