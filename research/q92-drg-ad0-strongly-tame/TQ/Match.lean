import TQ.Defs

/-! Matching lemmas: a biregular bipartite graph of positive degree has a perfect matching (Hall via
double counting); minimum vertex covers exist. -/

open Finset

set_option linter.unusedSectionVars false

namespace TQ

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem hasPM_empty (e : V → V → Prop) : HasPM (∅ : Finset V) ∅ e :=
  ⟨id, by simp, by simp, by simp⟩

theorem hasPM_of_eq_empty {L R : Finset V} (e : V → V → Prop) (hL : L = ∅) (hR : R = ∅) :
    HasPM L R e := by
  subst hL; subst hR; exact hasPM_empty e

/-- A `k`-biregular bipartite graph with `k > 0` has a perfect matching. -/
theorem hasPM_of_biregular (L R : Finset V) (e : V → V → Prop) [DecidableRel e] (k : ℕ)
    (hk : 0 < k) (hL : ∀ u ∈ L, #{v ∈ R | e u v} = k) (hR : ∀ v ∈ R, #{u ∈ L | e u v} = k) :
    HasPM L R e := by
  classical
  have hall : ∀ A : Finset L, #A ≤ #(A.biUnion (fun i => ({v ∈ R | e i.1 v} : Finset V))) := by
    intro A
    set N := A.biUnion (fun i => ({v ∈ R | e i.1 v} : Finset V))
    let A' : Finset V := A.map (Function.Embedding.subtype _)
    have hA' : #A' = #A := card_map _
    have key := card_mul_le_card_mul (r := e) (s := A') (t := N) (m := k) (n := k) ?_ ?_
    · rw [hA'] at key; exact Nat.le_of_mul_le_mul_right key hk
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := mem_map.1 ha
      rw [← hL i.1 i.2]
      apply card_le_card
      intro v hv
      rw [mem_filter] at hv
      rw [bipartiteAbove, mem_filter]
      exact ⟨mem_biUnion.2 ⟨i, hi, mem_filter.2 hv⟩, hv.2⟩
    · intro v hv
      obtain ⟨i, _, hvi⟩ := mem_biUnion.1 hv
      have hvR : v ∈ R := (mem_filter.1 hvi).1
      rw [← hR v hvR]
      apply card_le_card
      intro u hu
      rw [bipartiteBelow, mem_filter] at hu
      obtain ⟨j, _, rfl⟩ := mem_map.1 hu.1
      exact mem_filter.2 ⟨j.2, hu.2⟩
  obtain ⟨f, finj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective _).1 hall
  have hcard : #L * k = #R * k :=
    card_mul_eq_card_mul e (fun a ha => hL a ha) (fun b hb => hR b hb)
  have hLR : #L = #R := Nat.eq_of_mul_eq_mul_right hk hcard
  let g : V → V := fun u => if h : u ∈ L then f ⟨u, h⟩ else u
  have hg : ∀ u (h : u ∈ L), g u = f ⟨u, h⟩ := fun u h => by simp [g, h]
  have hmap : ∀ u ∈ L, g u ∈ R ∧ e u (g u) := by
    intro u hu
    rw [hg u hu]
    exact mem_filter.1 (hf ⟨u, hu⟩)
  have hinj : Set.InjOn g ↑L := by
    intro u hu w hw huw
    rw [hg u hu, hg w hw] at huw
    exact congrArg Subtype.val (finj huw)
  refine ⟨g, hmap, hinj, ?_⟩
  have hsub : L.image g ⊆ R := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
    exact (hmap u hu).1
  have himg : L.image g = R :=
    eq_of_subset_of_card_le hsub (by rw [card_image_of_injOn hinj, hLR])
  intro v hv
  have : v ∈ L.image g := by rw [himg]; exact hv
  obtain ⟨u, hu, rfl⟩ := mem_image.1 this
  exact ⟨u, hu, rfl⟩

/-- If every vertex of `L` has exactly `k` partners in `R` and vice versa, the bipartite graph restricted to
its non-isolated vertices `L'`, `R'` has a perfect matching (for `k = 0` both are empty). -/
theorem hasPM_nonisolated (L R L' R' : Finset V) (e : V → V → Prop) [DecidableRel e] (k : ℕ)
    (hL : ∀ u ∈ L, #{v ∈ R | e u v} = k) (hR : ∀ v ∈ R, #{u ∈ L | e u v} = k)
    (hL' : ∀ u, u ∈ L' ↔ u ∈ L ∧ ∃ v ∈ R, e u v) (hR' : ∀ v, v ∈ R' ↔ v ∈ R ∧ ∃ u ∈ L, e u v) :
    HasPM L' R' e := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · apply hasPM_of_eq_empty
    · ext u
      simp only [hL', Finset.notMem_empty, iff_false, not_and, not_exists]
      intro hu v hv he
      have := hL u hu
      rw [hk, card_eq_zero, filter_eq_empty_iff] at this
      exact this hv he
    · ext v
      simp only [hR', Finset.notMem_empty, iff_false, not_and, not_exists]
      intro hv u hu he
      have := hR v hv
      rw [hk, card_eq_zero, filter_eq_empty_iff] at this
      exact this hu he
  · have eL : L' = L := by
      ext u
      rw [hL']
      constructor
      · exact fun h => h.1
      · intro hu
        refine ⟨hu, ?_⟩
        have := hL u hu
        obtain ⟨v, hv⟩ := card_pos.1 (this ▸ hk)
        exact ⟨v, (mem_filter.1 hv).1, (mem_filter.1 hv).2⟩
    have eR : R' = R := by
      ext v
      rw [hR']
      constructor
      · exact fun h => h.1
      · intro hv
        refine ⟨hv, ?_⟩
        have := hR v hv
        obtain ⟨u, hu⟩ := card_pos.1 (this ▸ hk)
        exact ⟨u, (mem_filter.1 hu).1, (mem_filter.1 hu).2⟩
    rw [eL, eR]
    exact hasPM_of_biregular L R e k hk hL hR

/-- Minimum vertex covers exist. -/
theorem exists_minVC (L R : Finset V) (e : V → V → Prop) : ∃ C, IsMinVC L R e C := by
  classical
  let P := (L.disjSum R).powerset.filter (fun C => IsVC L R e C)
  have hfull : IsVC L R e (L.disjSum R) :=
    ⟨subset_refl _, fun u hu _ _ _ => Or.inl (by simpa using hu)⟩
  have hP : P.Nonempty := ⟨_, mem_filter.2 ⟨mem_powerset.2 (subset_refl _), hfull⟩⟩
  obtain ⟨C, hC, hmin⟩ := exists_min_image P card hP
  refine ⟨C, (mem_filter.1 hC).2, fun C' hC' => hmin C' ?_⟩
  exact mem_filter.2 ⟨mem_powerset.2 hC'.1, hC'⟩

end TQ
