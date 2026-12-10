import MathProofs.Erdos902.PaleyRepair.Cover
import MathProofs.Erdos902.PaleyRepair.Trie

/-!
# The per-centre profile tables

**Theorem (`profile_bound`).** For every centre `w` and every `G ⊆ M w` with `|G| ≤ 15`,
`cov w G ≤ tab_w(|G|)`, where `tab_w` is `tableA` for `w ∈ A` and `tableB` for `w ∈ B`.

By the multiplier symmetry it suffices to treat the centres `0 ∈ A` and `1 ∈ B`. At a
centre `c` the holes avoiding `c` are stored by their patterns on `M c` in a counting trie
(`trieAt c`), so that `cov c G = Z (trieAt c) (gvec c G)` (`cov_eq_Z`); the kernel then
runs `Trie.checkZ` over all patterns (`profile_check_zero`, `profile_check_one`).
Everything here is derived from `holeLists` and the bitmask model; the tables themselves
are the ones in `CoverBudget`.
-/

namespace PaleyRepair

open List

/-! ## Patterns at a centre -/

/-- The pattern of the hole `h` at centre `c`: which vertices of `M c` lie in `h`. -/
def pat (c : ℕ) (h : List ℕ) : List Bool := (Mlist c).map fun m => decide (m ∈ h)

/-- The holes avoiding `c`. -/
def holesAvoid (c : ℕ) : List (List ℕ) := holeLists.filter fun h => !decide (c ∈ h)

/-- The counting trie of the patterns of the holes avoiding `c`. -/
noncomputable def trieAt (c : ℕ) : Trie := Trie.build ((holesAvoid c).map (pat c))

/-- The pattern of a vertex set `G` at centre `c`. -/
def gvec (c : ℕ) (G : Finset V) : List Bool :=
  (Mlist c).map fun m => decide (m ∈ G.image Fin.val)

theorem le_map_map {α : Type*} (L : List α) (f g : α → Bool) :
    Trie.le (L.map f) (L.map g) = L.all fun m => !f m || g m := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [Trie.le, ih]

/-- The number of ones in the pattern of `G ⊆ M c` is `|G|`. -/
theorem count_gvec {c : V} {G : Finset V} (hG : G ⊆ M c) :
    (gvec c.val G).count true = G.card := by
  set L := (Mlist c.val).filter fun m => decide (m ∈ G.image Fin.val) with hL
  have himg : L.toFinset = G.image Fin.val := by
    ext m
    simp only [hL, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    intro hm
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hm
    exact mem_Mlist.2 ⟨x, hG hx, rfl⟩
  have hlen : (gvec c.val G).count true = L.length := by
    rw [gvec, List.count, List.countP_map, List.countP_eq_length_filter, hL]
    congr 1
  rw [hlen, ← List.toFinset_card_of_nodup ((Mlist_nodup _).filter _), himg,
    Finset.card_image_of_injective G Fin.val_injective]

/-- Counting the holes satisfying a predicate, through the list `holeLists`. -/
theorem card_filter_holes (P : Finset V → Prop) [DecidablePred P] :
    (holes.filter P).card = holeLists.countP fun h => decide (P (toFS h)) := by
  have hnd : (holeLists.map toFS).Nodup := List.Nodup.map_on toFS_injOn holeLists_nodup
  have h : holes.filter P = ((holeLists.map toFS).filter fun H => decide (P H)).toFinset := by
    ext H
    simp [holes]
  rw [h, List.toFinset_card_of_nodup (hnd.filter _), ← List.countP_eq_length_filter,
    List.countP_map]
  rfl

/-- **The trie computes the covering count.** -/
theorem cov_eq_Z (c : V) (G : Finset V) : cov c G = Trie.Z (trieAt c.val) (gvec c.val G) := by
  rw [cov, card_filter_holes, trieAt, Trie.Z_build, List.countP_map, holesAvoid,
    List.countP_filter]
  apply List.countP_congr
  intro h hh
  obtain ⟨-, -, hA, -⟩ := validHole_spec ((allL_iff _ _).1 holeLists_valid h hh)
  simp only [Function.comp, pat, gvec, le_map_map, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Bool.and_eq_true,
    Bool.not_eq_true', mem_toFS]
  constructor
  · rintro ⟨hc, hsub⟩
    refine ⟨fun m hm => ?_, hc⟩
    by_cases hmh : m ∈ h
    · right
      obtain ⟨x, hx, rfl⟩ := mem_Mlist.1 hm
      exact Finset.mem_image_of_mem _ (hsub (Finset.mem_filter.2 ⟨mem_toFS.2 hmh, (mem_M.1 hx).2⟩))
    · exact Or.inl hmh
  · rintro ⟨hall, hc⟩
    refine ⟨hc, fun x hx => ?_⟩
    rw [need, Finset.mem_filter, mem_toFS] at hx
    have hxM : x ∈ M c := mem_M.2 ⟨(hA x.val hx.1).2, hx.2⟩
    rcases hall x.val (mem_Mlist.2 ⟨x, hxM, rfl⟩) with h1 | h1
    · exact absurd hx.1 h1
    · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 h1
      rwa [← Fin.ext hyx]

/-! ## The kernel checks at the centres `0` and `1` -/

theorem tableA_mono' : ∀ j, j < 16 → ∀ i, i < j + 1 → tableA.getD i 0 ≤ tableA.getD j 0 := by
  decide +kernel

theorem tableB_mono' : ∀ j, j < 16 → ∀ i, i < j + 1 → tableB.getD i 0 ≤ tableB.getD j 0 := by
  decide +kernel

/-- Kernel check of the `tableA` profile at the centre `0 ∈ A`. -/
theorem profile_check_zero : Trie.checkZ tableA 16 (trieAt 0) 0 = true := by decide +kernel

/-- Kernel check of the `tableB` profile at the centre `1 ∈ B`. -/
theorem profile_check_one : Trie.checkZ tableB 17 (trieAt 1) 0 = true := by decide +kernel

theorem profile_at {c : V} {tab : List ℕ} {d : ℕ}
    (hmono : ∀ j, j < 16 → ∀ i, i < j + 1 → tab.getD i 0 ≤ tab.getD j 0)
    (hlen : (Mlist c.val).length = d) (hcheck : Trie.checkZ tab d (trieAt c.val) 0 = true)
    {G : Finset V} (hG : G ⊆ M c) (hcard : G.card ≤ 15) :
    cov c G ≤ tab.getD G.card 0 := by
  have hcount := count_gvec hG
  have := Trie.checkZ_sound tab (fun i j hij hj => hmono j hj i (by omega)) d _ 0 hcheck
    (gvec c.val G) (by rw [gvec, List.length_map, hlen]) (by omega)
  rw [cov_eq_Z]
  simpa [hcount] using this

/-! ## All centres, by symmetry -/

theorem InA_zero : InA 0 := by decide

theorem not_InA_one : ¬ InA 1 := by decide

theorem tabFor_base (w : V) : tabFor (base w) = tabFor w := by
  unfold tabFor
  rw [if_congr (base_InA_iff w) rfl rfl]

/-- **Profile bound.** For every centre `w` and every `G ⊆ M w` with `|G| ≤ 15`,
`cov w G ≤ tab_w(|G|)`. -/
theorem profile_bound (w : V) (G : Finset V) (hG : G ⊆ M w) (hcard : G.card ≤ 15) :
    cov w G ≤ (tabFor w).getD G.card 0 := by
  obtain ⟨a, ha⟩ := exists_auto w
  set G' := G.map a.symm.σ.toEmbedding with hG'
  have hback : G'.map a.σ.toEmbedding = G := by
    rw [hG', Finset.map_map]
    convert Finset.map_refl
    ext x
    simp [Auto.symm]
  have hcov : cov w G = cov (base w) G' := by
    rw [← cov_map a (base w) G', hback, ha]
  have hsub : G' ⊆ M (base w) := by
    intro x hx
    have hxG : a.σ x ∈ G := by
      rw [← hback]
      exact Finset.mem_map_of_mem _ hx
    have hM := hG hxG
    rw [← ha, M_map] at hM
    obtain ⟨y, hy, hyx⟩ := Finset.mem_map.1 hM
    rwa [← a.σ.injective hyx]
  have hcard' : G'.card = G.card := Finset.card_map _
  rw [hcov, ← tabFor_base, ← hcard']
  have hG'15 : G'.card ≤ 15 := by omega
  rcases (show base w = 0 ∨ base w = 1 by unfold base; split_ifs <;> simp) with hb | hb
  · rw [hb] at hsub ⊢
    have ht : tabFor 0 = tableA := by simp [tabFor, InA_zero]
    rw [ht]
    exact profile_at (c := 0) tableA_mono' Mlist_zero_length profile_check_zero hsub hG'15
  · rw [hb] at hsub ⊢
    have ht : tabFor 1 = tableB := by simp [tabFor, not_InA_one]
    rw [ht]
    exact profile_at (c := 1) tableB_mono' Mlist_one_length profile_check_one hsub hG'15

end PaleyRepair
