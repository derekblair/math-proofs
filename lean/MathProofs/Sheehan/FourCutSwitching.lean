import MathProofs.Sheehan.PortCut

/-!
# Marked Four-Cut Hamilton Switching Theorems

This module proves four unconditional marked Hamilton-cycle switching theorems across a four-edge
cut in any finite simple 4-regular graph decomposing into edge-disjoint red and blue Hamilton
cycles (`R` and `B`), natively supporting coincident port vertices:

1. `fourCut_markFreeSide_second_hamilton`: If one side of the 4-cut contains no internal marks,
   there is a second Hamilton cycle `H ≠ R` containing ALL red edges on the other side and ALL
   red cut edges (preserving arbitrarily many marks outside the mark-free side).
2. `fourCut_one_one_cut_second_hamilton`: If three red marks consist of one edge internal to `X`,
   one internal to `Xᶜ`, and one red cut edge (allowing coincident ports and shared vertices among
   the marks), there is a second Hamilton cycle `H ≠ R` containing all three marks.
3. `fourCut_aligned_two_one_second_hamilton`: If two distinct red marks lie in `X` and one red
   mark lies in `Xᶜ`, and some cross matching `T ∈ {II, III}` has aligned zero completion parity
   (`PStar_X(T) = false` and `P1_Y(T) = false`), there is a second Hamilton cycle `H ≠ R`
   containing all three marks (no arm-size bound).
4. `fourCut_repeated_ports_two_one_second_hamilton`: If two distinct red marks lie in `X` and one
   in `Xᶜ`, and both sides have a coincident port pair in the same cross matching `T ∈ {II, III}`,
   aligned zero parity holds automatically, yielding a second Hamilton cycle `H ≠ R` containing
   all three marks.
-/

open Finset
open scoped Classical

namespace Sheehan

/-! ### The three perfect matchings on `Fin 4` -/

namespace FourCut

/-- Reference matching `I = 01|23` (red cut pair `0,1`, blue cut pair `2,3`). -/
def matchI : PerfMatch 4 where
  mate | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2
  invol := by decide
  ne_self := by decide

/-- Cross matching `II = 02|13`. -/
def matchII : PerfMatch 4 where
  mate | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1
  invol := by decide
  ne_self := by decide

/-- Cross matching `III = 03|12`. -/
def matchIII : PerfMatch 4 where
  mate | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0
  invol := by decide
  ne_self := by decide

lemma matchI_ne_matchII : matchI ≠ matchII := by decide
lemma matchI_ne_matchIII : matchI ≠ matchIII := by decide
lemma matchII_ne_matchIII : matchII ≠ matchIII := by decide

/-- Every perfect matching on `Fin 4` is `matchI`, `matchII`, or `matchIII`. -/
lemma perfMatch4_cases (μ : PerfMatch 4) : μ = matchI ∨ μ = matchII ∨ μ = matchIII := by
  have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun ⟨k, hk⟩ => by
    by_cases h0 : k = 0; · exact Or.inl (Fin.ext h0)
    by_cases h1 : k = 1; · exact Or.inr (Or.inl (Fin.ext h1))
    by_cases h2 : k = 2; · exact Or.inr (Or.inr (Or.inl (Fin.ext h2)))
    exact Or.inr (Or.inr (Or.inr (Fin.ext (show k = 3 by omega))))
  have hbuild : ∀ (t : PerfMatch 4) (a b c d : Fin 4),
      (∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = d) →
      (c ≠ d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b) →
      μ.mate a = b →
      t.mate a = b → t.mate b = a → t.mate c = d → t.mate d = c →
      μ = t := by
    intro t a b c d huniv hne hab t1 t2 t3 t4
    have hba : μ.mate b = a := by rw [← hab, μ.invol]
    have hcd : μ.mate c = d := by
      rcases huniv (μ.mate c) with h | h | h | h
      · exfalso; have := congrArg μ.mate h; rw [μ.invol, hab] at this; exact hne.2.2.1 this
      · exfalso; have := congrArg μ.mate h; rw [μ.invol, hba] at this; exact hne.2.1 this
      · exact absurd h (μ.ne_self c)
      · exact h
    have hdc : μ.mate d = c := by rw [← hcd, μ.invol]
    apply PerfMatch.ext; funext x
    rcases huniv x with rfl | rfl | rfl | rfl
    · exact hab.trans t1.symm
    · exact hba.trans t2.symm
    · exact hcd.trans t3.symm
    · exact hdc.trans t4.symm
  rcases hfin4 (μ.mate 0) with h0 | h0 | h0 | h0
  · exact absurd h0 (μ.ne_self 0)
  · exact Or.inl (hbuild matchI 0 1 2 3 (by decide) (by decide) h0 rfl rfl rfl rfl)
  · exact Or.inr (Or.inl (hbuild matchII 0 2 1 3 (by decide) (by decide) h0 rfl rfl rfl rfl))
  · exact Or.inr (Or.inr (hbuild matchIII 0 3 1 2 (by decide) (by decide) h0 rfl rfl rfl rfl))

/-- Helper: exact two-element list of pairs of a `PerfMatch 4`, given any `i : Fin 4`. -/
lemma pairs_fin4_eq (t : PerfMatch 4) (i : Fin 4) :
    ∃ j : Fin 4, j ≠ i ∧ j ≠ t.mate i ∧
      t.pairs = {s(i, t.mate i), s(j, t.mate j)} ∧
      s(i, t.mate i) ≠ s(j, t.mate j) := by
  have h2 : t.pairs.card = 2 := t.card_pairs (m := 2)
  have hi : s(i, t.mate i) ∈ t.pairs := mem_image_of_mem _ (mem_univ i)
  have hcard1 : (t.pairs.erase s(i, t.mate i)).card = 1 := by
    have := card_erase_add_one hi; omega
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard1
  have he_mem : e ∈ t.pairs.erase s(i, t.mate i) := by rw [he]; exact mem_singleton_self e
  have he_ne : e ≠ s(i, t.mate i) := (mem_erase.mp he_mem).1
  rcases mem_image.mp (mem_of_mem_erase he_mem) with ⟨j, _, rfl⟩
  have hji : j ≠ i := fun h => he_ne (by rw [h])
  have hjm : j ≠ t.mate i := fun h => he_ne (by rw [h, t.invol, Sym2.eq_swap])
  refine ⟨j, hji, hjm, ?_, he_ne.symm⟩
  rw [← insert_erase hi, he]

/-- Helper: canonical embedding `Fin 2 ↪ Fin 4` selecting `i` and `t.mate i`. -/
def pairEmb (t : PerfMatch 4) (i : Fin 4) : Fin 2 ↪ Fin 4 :=
  ⟨fun k => if k.1 = 0 then i else t.mate i, by
    intro a b h
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · exact Fin.ext (ha.trans hb.symm)
    · simp only [ha, hb, ↓reduceIte] at h; exact absurd h.symm (t.ne_self i)
    · simp only [ha, hb, ↓reduceIte] at h; exact absurd h (t.ne_self i)
    · exact Fin.ext (by omega)⟩

/-- Unique perfect matching on `Fin 2`. -/
def matchFin2 : PerfMatch 2 :=
  ⟨fun k => if k.1 = 0 then 1 else 0, by decide, by decide⟩

lemma perfMatch2_eq_matchFin2 (μ : PerfMatch 2) : μ = matchFin2 := by
  apply PerfMatch.ext; funext ⟨k, hk⟩
  have hne : (μ.mate ⟨k, hk⟩).1 ≠ k := fun h => μ.ne_self ⟨k, hk⟩ (Fin.ext h)
  have hlt := (μ.mate ⟨k, hk⟩).2
  by_cases h0 : k = 0
  · subst h0; exact Fin.ext (show (μ.mate ⟨0, hk⟩).1 = 1 by omega)
  · have h1 : k = 1 := by omega
    subst h1; exact Fin.ext (show (μ.mate ⟨1, hk⟩).1 = 0 by omega)

/-! ### Local arm parity definitions and exact Thomason identities -/

section ArmParities

variable {VZ EZ : Type*} [Fintype VZ] [DecidableEq VZ] [Fintype EZ] [DecidableEq EZ]

/-- Helper: filter equality across distinct `Fintype` and `DecidablePred` instances on the same type. -/
lemma univ_filter_card_eq {α : Type*} (f₁ f₂ : Fintype α) {p : α → Prop}
    (d₁ d₂ : DecidablePred p) :
    (@Finset.filter α p d₁ (@Finset.univ α f₁)).card =
    (@Finset.filter α p d₂ (@Finset.univ α f₂)).card := by
  congr 1; ext a; simp [@Finset.mem_filter, @Finset.mem_univ]

/-- Single-mark 2-path-cover parity `D1 GZ pZ m t`: parity of partitions `(S, Sᶜ)` of `EZ` into
a spanning 2-path cover `S` of matching `t` containing `m` and a complementary internal Hamilton
cycle `Sᶜ`. -/
noncomputable def D1 (GZ : Multigraph VZ EZ) (pZ : Fin 4 → VZ) (m : EZ) (t : PerfMatch 4) : Bool :=
  decide (Odd (univ.filter fun S : Finset EZ =>
    GZ.IsPathCover (m := 2) pZ t S ∧ m ∈ S ∧ GZ.IsHamiltonCycle Sᶜ).card)

/-- Single-mark split-closure parity `P1 GZ pZ m t i`: if `t` is loop-free on `pZ`, the parity of
unordered Hamilton decompositions of `completeSide GZ pZ t` placing the two artificial edges of `t`
in different cycles with `m` in the cycle containing `s(i, t.mate i)`; `false` if `t` has a loop. -/
noncomputable def P1 (GZ : Multigraph VZ EZ) (pZ : Fin 4 → VZ) (m : EZ)
    (t : PerfMatch 4) (i : Fin 4) : Bool :=
  if hlf : Multigraph.IsLoopFree pZ t then
    let G_t := GZ.completeSide (m := 2) pZ t hlf
    let e_i : {e : Sym2 (Fin 4) // e ∈ t.pairs} := ⟨s(i, t.mate i), mem_image_of_mem _ (mem_univ i)⟩
    decide (Odd (univ.filter fun D : Sym2 (Finset (Sum EZ {e : Sym2 (Fin 4) // e ∈ t.pairs})) =>
      G_t.IsHamDecomp D ∧
      ∃ C₁ C₂, D = s(C₁, C₂) ∧ Sum.inr e_i ∈ C₁ ∧ Sum.inl m ∈ C₁ ∧
        ∀ a : {e : Sym2 (Fin 4) // e ∈ t.pairs}, a ≠ e_i → Sum.inr a ∈ C₂).card)
  else false

/-- Double-mark 2-path-cover parity `DStar GZ pZ m₁ m₂ t`: parity of partitions `(S, Sᶜ)` into a
spanning 2-path cover `S` of type `t` and internal Hamilton cycle `Sᶜ`, with EXACTLY ONE of
`m₁, m₂` in `S`. -/
noncomputable def DStar (GZ : Multigraph VZ EZ) (pZ : Fin 4 → VZ) (m₁ m₂ : EZ)
    (t : PerfMatch 4) : Bool :=
  decide (Odd (univ.filter fun S : Finset EZ =>
    GZ.IsPathCover (m := 2) pZ t S ∧ GZ.IsHamiltonCycle Sᶜ ∧
      ((m₁ ∈ S ∧ m₂ ∉ S) ∨ (m₁ ∉ S ∧ m₂ ∈ S))).card)

/-- Double-mark split-closure parity `PStar GZ pZ m₁ m₂ t`: if `t` is loop-free on `pZ`, parity of
unordered Hamilton decompositions of `completeSide GZ pZ t` with the two artificial edges in
different cycles and BOTH `m₁, m₂` in the same cycle (either one); `false` if `t` has a loop. -/
noncomputable def PStar (GZ : Multigraph VZ EZ) (pZ : Fin 4 → VZ) (m₁ m₂ : EZ)
    (t : PerfMatch 4) : Bool :=
  if hlf : Multigraph.IsLoopFree pZ t then
    let G_t := GZ.completeSide (m := 2) pZ t hlf
    let e₀ : {e : Sym2 (Fin 4) // e ∈ t.pairs} := ⟨s(0, t.mate 0), mem_image_of_mem _ (mem_univ 0)⟩
    decide (Odd (univ.filter fun D : Sym2 (Finset (Sum EZ {e : Sym2 (Fin 4) // e ∈ t.pairs})) =>
      G_t.IsHamDecomp D ∧
      ∃ C₁ C₂, D = s(C₁, C₂) ∧ Sum.inr e₀ ∈ C₁ ∧
        (∀ a : {e : Sym2 (Fin 4) // e ∈ t.pairs}, a ≠ e₀ → Sum.inr a ∈ C₂) ∧
        ((Sum.inl m₁ ∈ C₁ ∧ Sum.inl m₂ ∈ C₁) ∨ (Sum.inl m₁ ∈ C₂ ∧ Sum.inl m₂ ∈ C₂))).card)
  else false

/-- Helper: bijection between joined-closure Hamilton decompositions of `G_t` (with both artificial
edges in `C₁` and `C₁` satisfying predicate `Q` on its internal edges `S`) and
`Σ u ∈ {u : PerfMatch 4 | u ≠ t}, {S | IsPathCover u S ∧ Q S ∧ IsHamiltonCycle Sᶜ}`. -/
lemma card_joined_decomps_fin4 (GZ : Multigraph VZ EZ) (pZ : Fin 4 → VZ)
    (t : PerfMatch 4) (hlf : Multigraph.IsLoopFree pZ t) (Q : Finset EZ → Prop) :
    let G_t := GZ.completeSide (m := 2) pZ t hlf
    let S_art : Finset (Sum EZ {e : Sym2 (Fin 4) // e ∈ t.pairs}) :=
      (univ : Finset {e : Sym2 (Fin 4) // e ∈ t.pairs}).map ⟨Sum.inr, Sum.inr_injective⟩
    (univ.filter fun D : Sym2 (Finset (Sum EZ {e : Sym2 (Fin 4) // e ∈ t.pairs})) =>
      G_t.IsHamDecomp D ∧ ∃ C₁ C₂, D = s(C₁, C₂) ∧ S_art ⊆ C₁ ∧
        Q (univ.filter fun e => Sum.inl e ∈ C₁)).card =
    ∑ u ∈ (univ.filter fun u : PerfMatch 4 => u ≠ t),
      (univ.filter fun S : Finset EZ =>
        GZ.IsPathCover (m := 2) pZ u S ∧ Q S ∧ GZ.IsHamiltonCycle Sᶜ).card := by
  intro G_t S_art
  let fiber (u : PerfMatch 4) : Finset (Finset EZ) :=
    univ.filter fun S => GZ.IsPathCover (m := 2) pZ u S ∧ Q S ∧ GZ.IsHamiltonCycle Sᶜ
  change _ = ∑ u ∈ (univ.filter fun u : PerfMatch 4 => u ≠ t), (fiber u).card
  rw [← card_sigma]
  refine Finset.card_bij
    (fun D hD =>
      let C₁ := Classical.choose (mem_filter.mp hD).2.2
      let S : Finset EZ := univ.filter fun e => Sum.inl e ∈ C₁
      let hEx : ∃ u : PerfMatch 4, GZ.IsPathCover (m := 2) pZ u S ∧ PerfMatch.MatchConnected u t := by
        obtain ⟨C₂, hDeq, hsubA, _⟩ := Classical.choose_spec (mem_filter.mp hD).2.2
        have hord : G_t.IsOrderedHamDecomp C₁ C₂ := by
          have hH := (mem_filter.mp hD).2.1; rwa [hDeq] at hH
        have hC₁_eq : C₁ = S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S_art := by
          ext g
          rcases g with e | a
          · simp [S, S_art]
          · simp [S_art]; exact hsubA (mem_map.mpr ⟨a, mem_univ a, rfl⟩)
        exact (GZ.completeSide_isHamiltonCycle_iff (m := 2) (by omega) pZ t hlf S).mp
          (hC₁_eq ▸ hord.2.2.1)
      ⟨Classical.choose hEx, S⟩)
    ?_ ?_ ?_
  · intro D hD
    dsimp only
    set C₁ := Classical.choose (mem_filter.mp hD).2.2
    obtain ⟨C₂, hDeq, hsubA, hQC₁⟩ := Classical.choose_spec (mem_filter.mp hD).2.2
    have hord : G_t.IsOrderedHamDecomp C₁ C₂ := by
      have hH := (mem_filter.mp hD).2.1; rwa [hDeq] at hH
    set S : Finset EZ := univ.filter fun e => Sum.inl e ∈ C₁
    have hC₁_eq : C₁ = S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S_art := by
      ext g
      rcases g with e | a
      · simp [S, S_art]
      · simp [S_art]; exact hsubA (mem_map.mpr ⟨a, mem_univ a, rfl⟩)
    have hC₂_eq : C₂ = Sᶜ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext g
      rcases g with e | a
      · simp only [mem_map, mem_compl, S, mem_filter, mem_univ, true_and,
          Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right]
        constructor
        · intro h2 h1; exact Finset.disjoint_left.mp hord.1 h1 h2
        · intro hnot
          have hu : Sum.inl e ∈ C₁ ∪ C₂ := by rw [hord.2.1]; exact mem_univ _
          exact (mem_union.mp hu).resolve_left hnot
      · simp only [mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false,
          iff_false]
        intro h2; exact Finset.disjoint_left.mp hord.1 (hsubA (mem_map.mpr ⟨a, mem_univ a, rfl⟩)) h2
    have hSc_ham : GZ.IsHamiltonCycle Sᶜ := by
      have h2 := hord.2.2.2; rw [hC₂_eq] at h2
      refine ⟨?_, fun v => by rw [← GZ.deg_completeSide_internal (m := 2) pZ t hlf Sᶜ v]; exact h2.2 v⟩
      have : Nonempty VZ := h2.1.nonempty
      refine ⟨fun u v => ?_⟩
      rcases h2.1 u v with ⟨w⟩
      induction w with
      | nil => exact .refl _
      | @cons a b c hab _ ih =>
        obtain ⟨g, hg, hgend⟩ := (G_t.adj_toSimpleGraph_iff _ a b).mp hab
        rcases mem_map.mp hg with ⟨e, heSc, rfl⟩
        have hstep : (GZ.toSimpleGraph Sᶜ).Reachable a b := SimpleGraph.Adj.reachable ⟨e, heSc, hgend⟩
        exact hstep.trans ih
    have hEx_spec := Classical.choose_spec
      ((GZ.completeSide_isHamiltonCycle_iff (m := 2) (by omega) pZ t hlf S).mp (hC₁_eq ▸ hord.2.2.1))
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, (PerfMatch.matchConnected_fin4_iff _ t).mp hEx_spec.2⟩,
      mem_filter.mpr ⟨mem_univ _, hEx_spec.1, hQC₁, hSc_ham⟩⟩
  · intro D₁ hD₁ D₂ hD₂ hEq
    have hSeq : (univ.filter fun e : EZ => Sum.inl e ∈ Classical.choose (mem_filter.mp hD₁).2.2) =
        (univ.filter fun e : EZ => Sum.inl e ∈ Classical.choose (mem_filter.mp hD₂).2.2) :=
      congrArg Sigma.snd hEq
    obtain ⟨C₂₁, hD1eq, hsub1, _⟩ := Classical.choose_spec (mem_filter.mp hD₁).2.2
    obtain ⟨C₂₂, hD2eq, hsub2, _⟩ := Classical.choose_spec (mem_filter.mp hD₂).2.2
    set C₁₁ := Classical.choose (mem_filter.mp hD₁).2.2
    set C₁₂ := Classical.choose (mem_filter.mp hD₂).2.2
    have hC1_eq : C₁₁ = C₁₂ := by
      ext g
      rcases g with e | a
      · have := Finset.ext_iff.mp hSeq e; simpa using this
      · exact ⟨fun _ => hsub2 (mem_map.mpr ⟨a, mem_univ a, rfl⟩),
          fun _ => hsub1 (mem_map.mpr ⟨a, mem_univ a, rfl⟩)⟩
    have hord1 : G_t.IsOrderedHamDecomp C₁₁ C₂₁ := by have h := (mem_filter.mp hD₁).2.1; rwa [hD1eq] at h
    have hord2 : G_t.IsOrderedHamDecomp C₁₂ C₂₂ := by have h := (mem_filter.mp hD₂).2.1; rwa [hD2eq] at h
    have hC2_eq : C₂₁ = C₂₂ := by
      ext g
      have h1 : g ∈ C₂₁ ↔ g ∉ C₁₁ :=
        ⟨fun hm h => Finset.disjoint_left.mp hord1.1 h hm,
         fun hn => (mem_union.mp (hord1.2.1.symm ▸ mem_univ g)).resolve_left hn⟩
      have h2 : g ∈ C₂₂ ↔ g ∉ C₁₂ :=
        ⟨fun hm h => Finset.disjoint_left.mp hord2.1 h hm,
         fun hn => (mem_union.mp (hord2.2.1.symm ▸ mem_univ g)).resolve_left hn⟩
      rw [h1, h2, hC1_eq]
    rw [hD1eq, hD2eq, hC1_eq, hC2_eq]
  · intro ⟨u, S⟩ hmem
    rcases mem_sigma.mp hmem with ⟨hu, hS⟩
    have hne : u ≠ t := (mem_filter.mp hu).2
    have hconn : PerfMatch.MatchConnected u t := (PerfMatch.matchConnected_fin4_iff u t).mpr hne
    rcases (mem_filter.mp hS).2 with ⟨hP, hQS, hSc⟩
    let C₁ : Finset (Sum EZ {e : Sym2 (Fin 4) // e ∈ t.pairs}) :=
      S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S_art
    let C₂ : Finset (Sum EZ {e : Sym2 (Fin 4) // e ∈ t.pairs}) :=
      Sᶜ.map ⟨Sum.inl, Sum.inl_injective⟩
    have hC₁_ham : G_t.IsHamiltonCycle C₁ :=
      (GZ.completeSide_isHamiltonCycle_iff (m := 2) (by omega) pZ t hlf S).mpr ⟨u, hP, hconn⟩
    have hC₂_ham : G_t.IsHamiltonCycle C₂ := by
      refine ⟨?_, fun v => by rw [GZ.deg_completeSide_internal (m := 2) pZ t hlf Sᶜ v]; exact hSc.2 v⟩
      have : Nonempty VZ := hSc.1.nonempty
      refine ⟨fun x y => ?_⟩
      rcases hSc.1 x y with ⟨w⟩
      induction w with
      | nil => exact .refl _
      | @cons a b c hab _ ih =>
        obtain ⟨e, heSc, heend⟩ := (GZ.adj_toSimpleGraph_iff Sᶜ a b).mp hab
        have hstep : (G_t.toSimpleGraph C₂).Reachable a b :=
          SimpleGraph.Adj.reachable ⟨Sum.inl e, mem_map.mpr ⟨e, heSc, rfl⟩, heend⟩
        exact hstep.trans ih
    have hdisj : Disjoint C₁ C₂ := by
      rw [Finset.disjoint_left]
      intro g h1 h2
      rcases mem_map.mp h2 with ⟨e, heSc, rfl⟩
      rcases mem_union.mp h1 with h_in | h_art
      · rcases mem_map.mp h_in with ⟨e', he'S, hEq⟩
        have : e' = e := Sum.inl.inj (show Sum.inl e' = Sum.inl e from hEq)
        exact (mem_compl.mp heSc) (this ▸ he'S)
      · rcases mem_map.mp h_art with ⟨a, _, hEq⟩
        change Sum.inr a = Sum.inl e at hEq; exact nomatch hEq
    have hunion : C₁ ∪ C₂ = univ := by
      ext g
      simp only [mem_union, mem_univ, iff_true, C₁, C₂, S_art, mem_map,
        Function.Embedding.coeFn_mk]
      rcases g with e | a
      · by_cases he : e ∈ S
        · exact Or.inl (Or.inl ⟨e, he, rfl⟩)
        · exact Or.inr ⟨e, mem_compl.mpr he, rfl⟩
      · exact Or.inl (Or.inr ⟨a, trivial, rfl⟩)
    have hS_in_C₁ : (univ.filter fun e : EZ => Sum.inl e ∈ C₁) = S := by
      ext e; simp [C₁, S_art]
    have hD_mem : s(C₁, C₂) ∈ univ.filter fun D : Sym2 (Finset (Sum EZ {e : Sym2 (Fin 4) // e ∈ t.pairs})) =>
        G_t.IsHamDecomp D ∧ ∃ C₁ C₂, D = s(C₁, C₂) ∧ S_art ⊆ C₁ ∧
          Q (univ.filter fun e => Sum.inl e ∈ C₁) :=
      mem_filter.mpr ⟨mem_univ _, ⟨hdisj, hunion, hC₁_ham, hC₂_ham⟩, C₁, C₂, rfl,
        subset_union_right, hS_in_C₁ ▸ hQS⟩
    refine ⟨s(C₁, C₂), hD_mem, ?_⟩
    have hchoose_eq : Classical.choose (mem_filter.mp hD_mem).2.2 = C₁ := by
      obtain ⟨C₂', hEq, hsubA, _⟩ := Classical.choose_spec (mem_filter.mp hD_mem).2.2
      rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1.symm
      · exfalso
        let a₀ : {e : Sym2 (Fin 4) // e ∈ t.pairs} :=
          ⟨s(0, t.mate 0), mem_image_of_mem _ (mem_univ 0)⟩
        have hm : Sum.inr a₀ ∈ C₂ := h2 ▸ hsubA (mem_map.mpr ⟨a₀, mem_univ a₀, rfl⟩)
        rcases mem_map.mp hm with ⟨e, _, hEq'⟩
        change Sum.inl e = Sum.inr a₀ at hEq'; exact nomatch hEq'
    have hS_rec : (univ.filter fun e : EZ => Sum.inl e ∈ Classical.choose (mem_filter.mp hD_mem).2.2) = S := by
      rw [hchoose_eq]; exact hS_in_C₁
    have hfst : ∀ h : ∃ u' : PerfMatch 4,
        GZ.IsPathCover (m := 2) pZ u'
          (univ.filter fun e : EZ => Sum.inl e ∈ Classical.choose (mem_filter.mp hD_mem).2.2) ∧
        PerfMatch.MatchConnected u' t, Classical.choose h = u := by
      intro h
      have hP' := (Classical.choose_spec h).1
      have hP_rec : GZ.IsPathCover (m := 2) pZ u
          (univ.filter fun e : EZ => Sum.inl e ∈ Classical.choose (mem_filter.mp hD_mem).2.2) := by
        rw [hS_rec]; exact hP
      exact hP'.unique_matching hP_rec
    exact Sigma.ext (hfst _) (heq_of_eq hS_rec)

/-- Helper: two finsets on the same type with identical membership have equal cardinality
(immune to `DecidablePred` or `Fintype` instance mismatches). -/
private lemma card_eq_of_mem_iff {α : Type*} (s t : Finset α) (h : ∀ x, x ∈ s ↔ x ∈ t) :
    s.card = t.card :=
  Finset.card_bij (fun x _ => x) (fun x hx => (h x).mp hx) (fun _ _ _ _ h => h)
    (fun x hx => ⟨x, (h x).mpr hx, rfl⟩)

/-- Helper: parity of `a + b` when `Even (a + b)`. -/
lemma decide_odd_eq_of_even_add {a b : ℕ} (h : Even (a + b)) :
    decide (Odd a) = decide (Odd b) := by
  rcases h with ⟨k, hk⟩
  by_cases ha : Odd a
  · have hb : Odd b := by rcases ha with ⟨r, hr⟩; exact ⟨k - r - 1, by omega⟩
    simp [ha, hb]
  · have hb : ¬ Odd b := by
      intro ⟨r, hr⟩
      have ha_ev : a % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
        · exact h0
        · exact absurd (Nat.odd_iff.mpr h1) ha
      omega
    simp [ha, hb]

/-- Helper: parity of a sum of two naturals equals `xor` of their parities. -/
lemma decide_odd_add (a b : ℕ) :
    decide (Odd (a + b)) = xor (decide (Odd a)) (decide (Odd b)) := by
  by_cases ha : Odd a <;> by_cases hb : Odd b <;> simp [ha, hb]
  · rcases ha with ⟨r, hr⟩; rcases hb with ⟨s, hs⟩
    exact ⟨r + s + 1, by omega⟩
  · rcases ha with ⟨r, hr⟩
    have hb0 : b % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
      · exact h0
      · exact absurd (Nat.odd_iff.mpr h1) hb
    exact ⟨r + b / 2, by omega⟩
  · rcases hb with ⟨s, hs⟩
    have ha0 : a % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
      · exact h0
      · exact absurd (Nat.odd_iff.mpr h1) ha
    exact ⟨a / 2 + s, by omega⟩
  · have ha0 : a % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
      · exact h0
      · exact absurd (Nat.odd_iff.mpr h1) ha
    have hb0 : b % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
      · exact h0
      · exact absurd (Nat.odd_iff.mpr h1) hb
    exact ⟨a / 2 + b / 2, by omega⟩

/-- Helper: `{u : PerfMatch 4 | u ≠ t}` has exact 2 elements `{u₁, u₂}`. -/
lemma filter_ne_perfMatch4 (t u₁ u₂ : PerfMatch 4)
    (h1 : u₁ ≠ t) (h2 : u₂ ≠ t) (h12 : u₁ ≠ u₂) :
    (univ.filter fun u : PerfMatch 4 => u ≠ t) = {u₁, u₂} := by
  ext u
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · intro hne
    rcases perfMatch4_cases t with rfl | rfl | rfl <;>
      rcases perfMatch4_cases u₁ with rfl | rfl | rfl <;>
      rcases perfMatch4_cases u₂ with rfl | rfl | rfl <;>
      rcases perfMatch4_cases u with rfl | rfl | rfl <;>
      (first | exact Or.inl rfl | exact Or.inr rfl | exact False.elim (hne rfl)
             | exact False.elim (h1 rfl) | exact False.elim (h2 rfl) | exact False.elim (h12 rfl))
  · rintro (rfl | rfl) <;> assumption

/-- **Single-mark exact parity identity** (holds with coincident ports allowed!):
For any 4-port arm `GZ` (`3 ≤ |VZ|`, degree sum 4), internal mark `m`, matching `t : PerfMatch 4`,
and distinct complementary matchings `u₁, u₂ ≠ t`,
`P1 GZ pZ m t i = xor (D1 GZ pZ m u₁) (D1 GZ pZ m u₂)`. -/
theorem singleMark_parity_eq (GZ : Multigraph VZ EZ) (hV : 3 ≤ Fintype.card VZ)
    (pZ : Fin 4 → VZ) (hdeg : ∀ v : VZ, GZ.deg univ v + Multigraph.portMult pZ v = 4)
    (m : EZ) (t u₁ u₂ : PerfMatch 4)
    (h1 : u₁ ≠ t) (h2 : u₂ ≠ t) (h12 : u₁ ≠ u₂) (i : Fin 4) :
    P1 GZ pZ m t i = xor (D1 GZ pZ m u₁) (D1 GZ pZ m u₂) := by
  by_cases hlf : Multigraph.IsLoopFree pZ t
  · -- Loop-free case: Thomason Cor. 5.4 on `(Sum.inr e_i, Sum.inl m)`.
    let G_t := GZ.completeSide (m := 2) pZ t hlf
    have hreg_t : G_t.IsFourRegular := GZ.completeSide_isFourRegular (m := 2) pZ t hlf hdeg
    let e_i : {e : Sym2 (Fin 4) // e ∈ t.pairs} := ⟨s(i, t.mate i), mem_image_of_mem _ (mem_univ i)⟩
    obtain ⟨j, _, _, hpairs, hne_ij⟩ := pairs_fin4_eq t i
    let e_j : {e : Sym2 (Fin 4) // e ∈ t.pairs} := ⟨s(j, t.mate j), mem_image_of_mem _ (mem_univ j)⟩
    have heij_ne : e_j ≠ e_i := fun h => hne_ij (congrArg Subtype.val h).symm
    have huniv_pairs : (univ : Finset {e : Sym2 (Fin 4) // e ∈ t.pairs}) = {e_i, e_j} := by
      ext a
      simp only [mem_univ, mem_insert, mem_singleton, true_iff, Subtype.ext_iff]
      have ha : a.1 ∈ ({s(i, t.mate i), s(j, t.mate j)} : Finset (Sym2 (Fin 4))) := hpairs ▸ a.2
      simpa [e_i, e_j] using ha
    have hne_em : (Sum.inr e_i : Sum EZ {e : Sym2 (Fin 4) // e ∈ t.pairs}) ≠ Sum.inl m := by
      intro h; exact nomatch h
    have hev_same := G_t.thomason_even_same hreg_t hV hne_em
    let S_art : Finset (Sum EZ {e : Sym2 (Fin 4) // e ∈ t.pairs}) :=
      (univ : Finset {e : Sym2 (Fin 4) // e ∈ t.pairs}).map ⟨Sum.inr, Sum.inr_injective⟩
    let S_all := univ.filter fun D : Sym2 (Finset (Sum EZ {e : Sym2 (Fin 4) // e ∈ t.pairs})) =>
      G_t.IsHamDecomp D ∧ ∃ C₁ C₂, D = s(C₁, C₂) ∧ Sum.inr e_i ∈ C₁ ∧ Sum.inl m ∈ C₁
    let S_split := univ.filter fun D : Sym2 (Finset (Sum EZ {e : Sym2 (Fin 4) // e ∈ t.pairs})) =>
      G_t.IsHamDecomp D ∧ ∃ C₁ C₂, D = s(C₁, C₂) ∧ Sum.inr e_i ∈ C₁ ∧ Sum.inl m ∈ C₁ ∧
        ∀ a : {e : Sym2 (Fin 4) // e ∈ t.pairs}, a ≠ e_i → Sum.inr a ∈ C₂
    let S_join := univ.filter fun D : Sym2 (Finset (Sum EZ {e : Sym2 (Fin 4) // e ∈ t.pairs})) =>
      G_t.IsHamDecomp D ∧ ∃ C₁ C₂, D = s(C₁, C₂) ∧ S_art ⊆ C₁ ∧
        m ∈ (univ.filter fun e => Sum.inl e ∈ C₁)
    have hdisj : Disjoint S_split S_join := by
      rw [Finset.disjoint_left]
      intro D hA hB
      simp only [S_split, mem_filter, mem_univ, true_and] at hA
      rcases hA with ⟨hHam, C₁, C₂, hDeq, hei, _, hall2⟩
      subst hDeq
      simp only [S_join, mem_filter, mem_univ, true_and] at hB
      rcases hB with ⟨_, A, B, hEq, hsubA, _⟩
      have hord : G_t.IsOrderedHamDecomp C₁ C₂ := hHam
      have hejC₂ : Sum.inr e_j ∈ C₂ := hall2 e_j heij_ne
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Finset.disjoint_left.mp hord.1 (hsubA (mem_map.mpr ⟨e_j, mem_univ e_j, rfl⟩)) hejC₂
      · exact Finset.disjoint_left.mp hord.1 hei (hsubA (mem_map.mpr ⟨e_i, mem_univ e_i, rfl⟩))
    have hunion : S_all = S_split ∪ S_join := by
      ext D
      simp only [S_all, S_split, S_join, mem_filter, mem_univ, true_and, mem_union]
      constructor
      · rintro ⟨hHam, C₁, C₂, rfl, hei, hmC₁⟩
        have hord : G_t.IsOrderedHamDecomp C₁ C₂ := hHam
        have hju : Sum.inr e_j ∈ C₁ ∪ C₂ := by rw [hord.2.1]; exact mem_univ _
        rcases mem_union.mp hju with hj1 | hj2
        · right
          refine ⟨hHam, C₁, C₂, rfl, ?_, hmC₁⟩
          intro g hg
          rcases mem_map.mp hg with ⟨a, _, rfl⟩
          have ha : a = e_i ∨ a = e_j := by
            have : a ∈ ({e_i, e_j} : Finset _) := by rw [← huniv_pairs]; exact mem_univ a
            simpa using this
          rcases ha with rfl | rfl <;> assumption
        · left
          refine ⟨hHam, C₁, C₂, rfl, hei, hmC₁, fun a ha => ?_⟩
          have hmem : a = e_i ∨ a = e_j := by
            have : a ∈ ({e_i, e_j} : Finset _) := by rw [← huniv_pairs]; exact mem_univ a
            simpa using this
          rw [hmem.resolve_left ha]; exact hj2
      · rintro (⟨hHam, C₁, C₂, rfl, hei, hmC₁, _⟩ | ⟨hHam, C₁, C₂, rfl, hsubA, hmC₁⟩)
        · exact ⟨hHam, C₁, C₂, rfl, hei, hmC₁⟩
        · exact ⟨hHam, C₁, C₂, rfl, hsubA (mem_map.mpr ⟨e_i, mem_univ e_i, rfl⟩), hmC₁⟩
    have hev_all : Even S_all.card := by
      rcases hev_same with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [← hk]
      dsimp only [S_all]
      exact univ_filter_card_eq _ _ _ _
    rw [hunion, card_union_of_disjoint hdisj] at hev_all
    have hP1_eq : P1 GZ pZ m t i = decide (Odd S_split.card) := by
      unfold P1; simp only [hlf, ↓reduceDIte]
      exact congrArg (fun n => decide (Odd n))
        (card_eq_of_mem_iff _ _ fun D => by simp only [S_split, mem_filter, mem_univ, true_and]; rfl)
    have hjoin_eq : S_join.card =
        (univ.filter fun S : Finset EZ => GZ.IsPathCover (m := 2) pZ u₁ S ∧ m ∈ S ∧ GZ.IsHamiltonCycle Sᶜ).card +
        (univ.filter fun S : Finset EZ => GZ.IsPathCover (m := 2) pZ u₂ S ∧ m ∈ S ∧ GZ.IsHamiltonCycle Sᶜ).card := by
      have hj := card_joined_decomps_fin4 GZ pZ t hlf (fun S => m ∈ S)
      rw [filter_ne_perfMatch4 t u₁ u₂ h1 h2 h12, sum_pair h12] at hj
      calc S_join.card
          = _ := card_eq_of_mem_iff S_join _ (fun D => by simp only [S_join, mem_filter, mem_univ, true_and]; rfl)
        _ = _ := hj
        _ = _ := by
          congr 1
          · exact card_eq_of_mem_iff _ _ fun S => by simp only [mem_filter, mem_univ, true_and]
          · exact card_eq_of_mem_iff _ _ fun S => by simp only [mem_filter, mem_univ, true_and]
    have hD1_eq : ∀ u : PerfMatch 4,
        decide (Odd (univ.filter fun S : Finset EZ =>
          GZ.IsPathCover (m := 2) pZ u S ∧ m ∈ S ∧ GZ.IsHamiltonCycle Sᶜ).card) = D1 GZ pZ m u := by
      intro u; unfold D1
      exact congrArg (fun n => decide (Odd n))
        (card_eq_of_mem_iff _ _ fun S => by simp only [mem_filter, mem_univ, true_and])
    rw [hP1_eq, decide_odd_eq_of_even_add hev_all, hjoin_eq, decide_odd_add, hD1_eq u₁, hD1_eq u₂]
  · -- Loop case (`¬ IsLoopFree pZ t`): `P1 = false`, and both `D1 u₁ = false`, `D1 u₂ = false`!
    have hP1 : P1 GZ pZ m t i = false := by unfold P1; simp [hlf]
    rw [hP1]
    have hloop : ∃ k : Fin 4, pZ k = pZ (t.mate k) := by
      by_contra hall; push Not at hall; exact hlf hall
    obtain ⟨k, hk⟩ := hloop
    have hD_zero : ∀ u : PerfMatch 4, u ≠ t → D1 GZ pZ m u = false := by
      intro u hne
      unfold D1
      rw [decide_eq_false_iff_not]
      have hEmpty : (univ.filter fun S : Finset EZ =>
          GZ.IsPathCover (m := 2) pZ u S ∧ m ∈ S ∧ GZ.IsHamiltonCycle Sᶜ) = ∅ := by
        rw [filter_eq_empty_iff]
        intro S _ ⟨hP, _, _⟩
        have hmate := hP.pair_of_coincident (t.ne_self k).symm hk
        -- On `Fin 4`, sharing one pair `{k, t.mate k}` forces `u = t`!
        have hconn_not : ¬ PerfMatch.MatchConnected u t := by
          intro hconn
          have hcomp : ∀ x : Fin 4, (PerfMatch.unionGraph u t).Reachable k x →
              x = k ∨ x = t.mate k := by
            intro x ⟨w⟩
            have hstep : ∀ a b : Fin 4, (PerfMatch.unionGraph u t).Adj a b →
                (a = k ∨ a = t.mate k) → (b = k ∨ b = t.mate k) := by
              intro a b hab ha
              rcases ha with rfl | rfl <;> rcases hab with rfl | rfl
              · exact Or.inr hmate
              · exact Or.inr rfl
              · exact Or.inl (by rw [← hmate, u.invol])
              · exact Or.inl (t.invol k)
            have hwalk : ∀ {a b : Fin 4} (q : (PerfMatch.unionGraph u t).Walk a b),
                (a = k ∨ a = t.mate k) → (b = k ∨ b = t.mate k) := by
              intro a b q; induction q with
              | nil => exact id
              | cons hab _ ih => intro ha; exact ih (hstep _ _ hab ha)
            exact hwalk w (Or.inl rfl)
          have hall4 : (univ : Finset (Fin 4)) ⊆ {k, t.mate k} := fun x _ => by
            rcases hcomp x (hconn k x) with rfl | rfl <;> simp
          have hle := card_le_card hall4
          have h4 : (univ : Finset (Fin 4)).card = 4 := by simp
          have h2 : ({k, t.mate k} : Finset (Fin 4)).card ≤ 2 := card_le_two
          omega
        exact hconn_not ((PerfMatch.matchConnected_fin4_iff u t).mpr hne)
      rw [hEmpty, card_empty]; simp
    rw [hD_zero u₁ h1, hD_zero u₂ h2]; rfl

/-- In particular, `P1 GZ pZ m t i` is independent of the choice of port `i` within `t`, and the
XOR across the three matchings `matchI, matchII, matchIII` is `false`. -/
lemma singleMark_sum_zero (GZ : Multigraph VZ EZ) (hV : 3 ≤ Fintype.card VZ)
    (pZ : Fin 4 → VZ) (hdeg : ∀ v : VZ, GZ.deg univ v + Multigraph.portMult pZ v = 4)
    (m : EZ) (i₁ i₂ i₃ : Fin 4) :
    xor (P1 GZ pZ m matchI i₁) (xor (P1 GZ pZ m matchII i₂) (P1 GZ pZ m matchIII i₃)) = false := by
  rw [singleMark_parity_eq GZ hV pZ hdeg m matchI matchII matchIII
        matchI_ne_matchII.symm matchI_ne_matchIII.symm matchII_ne_matchIII i₁,
      singleMark_parity_eq GZ hV pZ hdeg m matchII matchI matchIII
        matchI_ne_matchII matchII_ne_matchIII.symm matchI_ne_matchIII i₂,
      singleMark_parity_eq GZ hV pZ hdeg m matchIII matchI matchII
        matchI_ne_matchIII matchII_ne_matchIII matchI_ne_matchII i₃]
  cases D1 GZ pZ m matchI <;> cases D1 GZ pZ m matchII <;> cases D1 GZ pZ m matchIII <;> rfl

/-- **Double-mark exact parity identity** (holds with coincident ports allowed!):
For any 4-port arm `GZ` (`3 ≤ |VZ|`, degree sum 4), two internal marks `m₁, m₂`, matching `t`,
and complementary matchings `u₁, u₂ ≠ t`,
`PStar GZ pZ m₁ m₂ t = xor (DStar GZ pZ m₁ m₂ u₁) (DStar GZ pZ m₁ m₂ u₂)`. -/
theorem doubleMark_parity_eq (GZ : Multigraph VZ EZ) (hV : 3 ≤ Fintype.card VZ)
    (pZ : Fin 4 → VZ) (hdeg : ∀ v : VZ, GZ.deg univ v + Multigraph.portMult pZ v = 4)
    (m₁ m₂ : EZ) (t u₁ u₂ : PerfMatch 4)
    (h1 : u₁ ≠ t) (h2 : u₂ ≠ t) (h12 : u₁ ≠ u₂) :
    PStar GZ pZ m₁ m₂ t = xor (DStar GZ pZ m₁ m₂ u₁) (DStar GZ pZ m₁ m₂ u₂) := by
  by_cases hlf : Multigraph.IsLoopFree pZ t
  · let G_t := GZ.completeSide (m := 2) pZ t hlf
    have hreg_t : G_t.IsFourRegular := GZ.completeSide_isFourRegular (m := 2) pZ t hlf hdeg
    let e₀ : {e : Sym2 (Fin 4) // e ∈ t.pairs} := ⟨s(0, t.mate 0), mem_image_of_mem _ (mem_univ 0)⟩
    obtain ⟨j, _, _, hpairs, hne_0j⟩ := pairs_fin4_eq t 0
    let e₁ : {e : Sym2 (Fin 4) // e ∈ t.pairs} := ⟨s(j, t.mate j), mem_image_of_mem _ (mem_univ j)⟩
    have he01 : e₁ ≠ e₀ := fun h => hne_0j (congrArg Subtype.val h).symm
    have huniv_pairs : (univ : Finset {e : Sym2 (Fin 4) // e ∈ t.pairs}) = {e₀, e₁} := by
      ext a
      simp only [mem_univ, mem_insert, mem_singleton, true_iff, Subtype.ext_iff]
      have ha : a.1 ∈ ({s(0, t.mate 0), s(j, t.mate j)} : Finset (Sym2 (Fin 4))) := hpairs ▸ a.2
      simpa [e₀, e₁] using ha
    -- Step 1: Thomason Cor. 5.1 on `(e₀, e₁)` gives `Even (#split_same + #split_diff)`.
    have hne_01_sum : (Sum.inr e₀ : Sum EZ {e : Sym2 (Fin 4) // e ∈ t.pairs}) ≠ Sum.inr e₁ :=
      fun h => he01 (Sum.inr.inj h).symm
    have hev_diff01 := G_t.thomason_even_diff hreg_t hne_01_sum
    let T_split := univ.filter fun D : Sym2 (Finset (Sum EZ {e : Sym2 (Fin 4) // e ∈ t.pairs})) =>
      G_t.IsHamDecomp D ∧ ∃ C₁ C₂, D = s(C₁, C₂) ∧ Sum.inr e₀ ∈ C₁ ∧ Sum.inr e₁ ∈ C₂
    have hev_Tsplit : Even T_split.card := by
      rcases hev_diff01 with ⟨k, hk⟩
      refine ⟨k, ?_⟩; rw [← hk]; dsimp only [T_split]; exact univ_filter_card_eq _ _ _ _
    let T_same := T_split.filter fun D =>
      ∃ C₁ C₂, D = s(C₁, C₂) ∧ Sum.inr e₀ ∈ C₁ ∧ Sum.inr e₁ ∈ C₂ ∧
        ((Sum.inl m₁ ∈ C₁ ∧ Sum.inl m₂ ∈ C₁) ∨ (Sum.inl m₁ ∈ C₂ ∧ Sum.inl m₂ ∈ C₂))
    let T_xor := T_split.filter fun D =>
      ∃ C₁ C₂, D = s(C₁, C₂) ∧ Sum.inr e₀ ∈ C₁ ∧ Sum.inr e₁ ∈ C₂ ∧
        ((Sum.inl m₁ ∈ C₁ ∧ Sum.inl m₂ ∈ C₂) ∨ (Sum.inl m₁ ∈ C₂ ∧ Sum.inl m₂ ∈ C₁))
    have hdisj_sx : Disjoint T_same T_xor := by
      rw [Finset.disjoint_left]
      intro D hA hB
      have hHam := (mem_filter.mp (mem_filter.mp hA).1).2.1
      rcases (mem_filter.mp hA).2 with ⟨C₁, C₂, hDeq, h0A, h1A, hsA⟩
      subst hDeq
      rcases (mem_filter.mp hB).2 with ⟨A, B, hEq, h0B, h1B, hxB⟩
      have hord : G_t.IsOrderedHamDecomp C₁ C₂ := hHam
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hsA with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hxB with ⟨b1, b2⟩ | ⟨b1, b2⟩
        · exact Finset.disjoint_left.mp hord.1 a2 b2
        · exact Finset.disjoint_left.mp hord.1 a1 b1
        · exact Finset.disjoint_left.mp hord.1 b1 a1
        · exact Finset.disjoint_left.mp hord.1 b2 a2
      · exact Finset.disjoint_left.mp hord.1 h0A h0B
    have hunion_sx : T_split = T_same ∪ T_xor := by
      ext D
      simp only [T_same, T_xor, mem_union, mem_filter]
      constructor
      · intro hD
        rcases (mem_filter.mp hD).2 with ⟨hHam, C₁, C₂, rfl, h0, h1⟩
        have hord : G_t.IsOrderedHamDecomp C₁ C₂ := hHam
        have hm1 : Sum.inl m₁ ∈ C₁ ∪ C₂ := by rw [hord.2.1]; exact mem_univ _
        have hm2 : Sum.inl m₂ ∈ C₁ ∪ C₂ := by rw [hord.2.1]; exact mem_univ _
        rcases mem_union.mp hm1 with h11 | h12 <;> rcases mem_union.mp hm2 with h21 | h22
        · exact Or.inl ⟨hD, C₁, C₂, rfl, h0, h1, Or.inl ⟨h11, h21⟩⟩
        · exact Or.inr ⟨hD, C₁, C₂, rfl, h0, h1, Or.inl ⟨h11, h22⟩⟩
        · exact Or.inr ⟨hD, C₁, C₂, rfl, h0, h1, Or.inr ⟨h12, h21⟩⟩
        · exact Or.inl ⟨hD, C₁, C₂, rfl, h0, h1, Or.inr ⟨h12, h22⟩⟩
      · rintro (⟨hD, _⟩ | ⟨hD, _⟩) <;> exact hD
    -- Step 2: Compare `T_same` with `PStar` definition.
    have hPStar_eq : PStar GZ pZ m₁ m₂ t = decide (Odd T_same.card) := by
      unfold PStar; simp only [hlf, ↓reduceDIte]
      refine congrArg (fun n => decide (Odd n)) (card_eq_of_mem_iff _ T_same fun D => ?_)
      simp only [T_same, T_split, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hHam, C₁, C₂, rfl, h0, hall2, hm⟩
        exact ⟨⟨hHam, C₁, C₂, rfl, h0, hall2 e₁ he01⟩, C₁, C₂, rfl, h0, hall2 e₁ he01, hm⟩
      · rintro ⟨⟨hHam, _⟩, C₁, C₂, rfl, h0, h1, hm⟩
        refine ⟨hHam, C₁, C₂, rfl, h0, fun a ha => ?_, hm⟩
        have hmem : a = e₀ ∨ a = e₁ := by
          have : a ∈ ({e₀, e₁} : Finset _) := by rw [← huniv_pairs]; exact mem_univ a
          simpa using this
        rw [hmem.resolve_left ha]; exact h1
    -- Step 3: Apply Thomason Cor. 5.4 to `(e₀, m₁)` and `(e₀, m₂)`, then XOR their mod-2 sums!
    have hev_m1 : Even (univ.filter fun D : Sym2 (Finset (Sum EZ {e : Sym2 (Fin 4) // e ∈ t.pairs})) =>
        G_t.IsHamDecomp D ∧ ∃ C₁ C₂, D = s(C₁, C₂) ∧ Sum.inr e₀ ∈ C₁ ∧ Sum.inl m₁ ∈ C₁).card := by
      have h := G_t.thomason_even_same hreg_t hV (e₁ := Sum.inr e₀) (e₂ := Sum.inl m₁) (fun h => nomatch h)
      rcases h with ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [← hk]; exact univ_filter_card_eq _ _ _ _
    have hev_m2 : Even (univ.filter fun D : Sym2 (Finset (Sum EZ {e : Sym2 (Fin 4) // e ∈ t.pairs})) =>
        G_t.IsHamDecomp D ∧ ∃ C₁ C₂, D = s(C₁, C₂) ∧ Sum.inr e₀ ∈ C₁ ∧ Sum.inl m₂ ∈ C₁).card := by
      have h := G_t.thomason_even_same hreg_t hV (e₁ := Sum.inr e₀) (e₂ := Sum.inl m₂) (fun h => nomatch h)
      rcases h with ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [← hk]; exact univ_filter_card_eq _ _ _ _
    -- Symmetric-difference parity lemma: `(A.card + B.card) % 2 = ((A \ B) ∪ (B \ A)).card % 2`!
    set A₁ := univ.filter fun D : Sym2 (Finset (Sum EZ {e : Sym2 (Fin 4) // e ∈ t.pairs})) =>
      G_t.IsHamDecomp D ∧ ∃ C₁ C₂, D = s(C₁, C₂) ∧ Sum.inr e₀ ∈ C₁ ∧ Sum.inl m₁ ∈ C₁
    set A₂ := univ.filter fun D : Sym2 (Finset (Sum EZ {e : Sym2 (Fin 4) // e ∈ t.pairs})) =>
      G_t.IsHamDecomp D ∧ ∃ C₁ C₂, D = s(C₁, C₂) ∧ Sum.inr e₀ ∈ C₁ ∧ Sum.inl m₂ ∈ C₁
    have hev_symm : Even ((A₁ \ A₂) ∪ (A₂ \ A₁)).card := by
      rcases hev_m1 with ⟨a, ha⟩
      rcases hev_m2 with ⟨b, hb⟩
      have hAB : (A₁ \ A₂).card + (A₁ ∩ A₂).card = A₁.card := card_sdiff_add_card_inter A₁ A₂
      have hBA : (A₂ \ A₁).card + (A₁ ∩ A₂).card = A₂.card := by
        rw [inter_comm]; exact card_sdiff_add_card_inter A₂ A₁
      have hd : Disjoint (A₁ \ A₂) (A₂ \ A₁) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; exact (mem_sdiff.mp hx1).2 (mem_sdiff.mp hx2).1
      rw [card_union_of_disjoint hd]
      refine ⟨a + b - (A₁ ∩ A₂).card, ?_⟩
      omega
    -- Partition `(A₁ \ A₂) ∪ (A₂ \ A₁)` into `T_xor` (split closures) and `J_xor` (joined closures)!
    let S_art : Finset (Sum EZ {e : Sym2 (Fin 4) // e ∈ t.pairs}) :=
      (univ : Finset {e : Sym2 (Fin 4) // e ∈ t.pairs}).map ⟨Sum.inr, Sum.inr_injective⟩
    let J_xor := univ.filter fun D : Sym2 (Finset (Sum EZ {e : Sym2 (Fin 4) // e ∈ t.pairs})) =>
      G_t.IsHamDecomp D ∧ ∃ C₁ C₂, D = s(C₁, C₂) ∧ S_art ⊆ C₁ ∧
        let S := univ.filter fun e => Sum.inl e ∈ C₁
        (m₁ ∈ S ∧ m₂ ∉ S) ∨ (m₁ ∉ S ∧ m₂ ∈ S)
    have hdisj_tj : Disjoint T_xor J_xor := by
      rw [Finset.disjoint_left]
      intro D hA hB
      simp only [T_xor, T_split, mem_filter, mem_univ, true_and] at hA
      rcases hA with ⟨⟨hHam, _⟩, C₁, C₂, hDeq, h0, h1, _⟩
      subst hDeq
      simp only [J_xor, mem_filter, mem_univ, true_and] at hB
      rcases hB with ⟨_, A, B, hEq, hsubA, _⟩
      have hord : G_t.IsOrderedHamDecomp C₁ C₂ := hHam
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Finset.disjoint_left.mp hord.1 (hsubA (mem_map.mpr ⟨e₁, mem_univ e₁, rfl⟩)) h1
      · exact Finset.disjoint_left.mp hord.1 h0 (hsubA (mem_map.mpr ⟨e₀, mem_univ e₀, rfl⟩))
    have hsymm_eq : (A₁ \ A₂) ∪ (A₂ \ A₁) = T_xor ∪ J_xor := by
      ext D
      simp only [mem_union, mem_sdiff, A₁, A₂, T_xor, T_split, J_xor, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨⟨hHam, C₁, C₂, rfl, h0, hm1⟩, hnot2⟩ | ⟨⟨hHam, C₁, C₂, rfl, h0, hm2⟩, hnot1⟩)
        · have hord : G_t.IsOrderedHamDecomp C₁ C₂ := hHam
          have hm2_not1 : Sum.inl m₂ ∉ C₁ := fun hm => hnot2 ⟨hHam, C₁, C₂, rfl, h0, hm⟩
          have hm2_2 : Sum.inl m₂ ∈ C₂ :=
            (mem_union.mp (hord.2.1.symm ▸ mem_univ _)).resolve_left hm2_not1
          rcases mem_union.mp (hord.2.1.symm ▸ mem_univ (Sum.inr e₁)) with he1_1 | he1_2
          · right; refine ⟨hHam, C₁, C₂, rfl, ?_, Or.inl ⟨hm1, hm2_not1⟩⟩
            intro g hg; rcases mem_map.mp hg with ⟨a, _, rfl⟩
            have ha : a = e₀ ∨ a = e₁ := by
              have : a ∈ ({e₀, e₁} : Finset _) := by rw [← huniv_pairs]; exact mem_univ a
              simpa using this
            rcases ha with rfl | rfl <;> assumption
          · left; exact ⟨⟨hHam, C₁, C₂, rfl, h0, he1_2⟩, C₁, C₂, rfl, h0, he1_2, Or.inl ⟨hm1, hm2_2⟩⟩
        · have hord : G_t.IsOrderedHamDecomp C₁ C₂ := hHam
          have hm1_not1 : Sum.inl m₁ ∉ C₁ := fun hm => hnot1 ⟨hHam, C₁, C₂, rfl, h0, hm⟩
          have hm1_2 : Sum.inl m₁ ∈ C₂ :=
            (mem_union.mp (hord.2.1.symm ▸ mem_univ _)).resolve_left hm1_not1
          rcases mem_union.mp (hord.2.1.symm ▸ mem_univ (Sum.inr e₁)) with he1_1 | he1_2
          · right; refine ⟨hHam, C₁, C₂, rfl, ?_, Or.inr ⟨hm1_not1, hm2⟩⟩
            intro g hg; rcases mem_map.mp hg with ⟨a, _, rfl⟩
            have ha : a = e₀ ∨ a = e₁ := by
              have : a ∈ ({e₀, e₁} : Finset _) := by rw [← huniv_pairs]; exact mem_univ a
              simpa using this
            rcases ha with rfl | rfl <;> assumption
          · left; exact ⟨⟨hHam, C₁, C₂, rfl, h0, he1_2⟩, C₁, C₂, rfl, h0, he1_2, Or.inr ⟨hm1_2, hm2⟩⟩
      · rintro (⟨⟨hHam, _⟩, C₁, C₂, rfl, h0, h1, ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩⟩ |
          ⟨hHam, C₁, C₂, rfl, hsubA, ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩⟩)
        · have hord : G_t.IsOrderedHamDecomp C₁ C₂ := hHam
          left; refine ⟨⟨hHam, C₁, C₂, rfl, h0, hm1⟩, fun ⟨_, A, B, hEq, h0A, hm2A⟩ => ?_⟩
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Finset.disjoint_left.mp hord.1 hm2A hm2
          · exact Finset.disjoint_left.mp hord.1 h0 h0A
        · have hord : G_t.IsOrderedHamDecomp C₁ C₂ := hHam
          right; refine ⟨⟨hHam, C₁, C₂, rfl, h0, hm2⟩, fun ⟨_, A, B, hEq, h0A, hm1A⟩ => ?_⟩
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Finset.disjoint_left.mp hord.1 hm1A hm1
          · exact Finset.disjoint_left.mp hord.1 h0 h0A
        · have hord : G_t.IsOrderedHamDecomp C₁ C₂ := hHam
          have h0 : Sum.inr e₀ ∈ C₁ := hsubA (mem_map.mpr ⟨e₀, mem_univ e₀, rfl⟩)
          left; refine ⟨⟨hHam, C₁, C₂, rfl, h0, hm1⟩, fun ⟨_, A, B, hEq, h0A, hm2A⟩ => ?_⟩
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hm2 hm2A
          · exact Finset.disjoint_left.mp hord.1 h0 h0A
        · have hord : G_t.IsOrderedHamDecomp C₁ C₂ := hHam
          have h0 : Sum.inr e₀ ∈ C₁ := hsubA (mem_map.mpr ⟨e₀, mem_univ e₀, rfl⟩)
          right; refine ⟨⟨hHam, C₁, C₂, rfl, h0, hm2⟩, fun ⟨_, A, B, hEq, h0A, hm1A⟩ => ?_⟩
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hm1 hm1A
          · exact Finset.disjoint_left.mp hord.1 h0 h0A
    rw [hunion_sx, card_union_of_disjoint hdisj_sx] at hev_Tsplit
    rw [hsymm_eq, card_union_of_disjoint hdisj_tj] at hev_symm
    have hjoin_eq : J_xor.card =
        (univ.filter fun S : Finset EZ =>
          GZ.IsPathCover (m := 2) pZ u₁ S ∧ GZ.IsHamiltonCycle Sᶜ ∧
          ((m₁ ∈ S ∧ m₂ ∉ S) ∨ (m₁ ∉ S ∧ m₂ ∈ S))).card +
        (univ.filter fun S : Finset EZ =>
          GZ.IsPathCover (m := 2) pZ u₂ S ∧ GZ.IsHamiltonCycle Sᶜ ∧
          ((m₁ ∈ S ∧ m₂ ∉ S) ∨ (m₁ ∉ S ∧ m₂ ∈ S))).card := by
      have hj := card_joined_decomps_fin4 GZ pZ t hlf
        (fun S => (m₁ ∈ S ∧ m₂ ∉ S) ∨ (m₁ ∉ S ∧ m₂ ∈ S))
      rw [filter_ne_perfMatch4 t u₁ u₂ h1 h2 h12, sum_pair h12] at hj
      calc J_xor.card
          = _ := card_eq_of_mem_iff J_xor _ (fun D => by simp only [J_xor, mem_filter, mem_univ, true_and]; rfl)
        _ = _ := hj
        _ = _ := by
          congr 1
          · exact card_eq_of_mem_iff _ _ fun S => by simp only [mem_filter, mem_univ, true_and]; tauto
          · exact card_eq_of_mem_iff _ _ fun S => by simp only [mem_filter, mem_univ, true_and]; tauto
    have hDStar_dec : ∀ u : PerfMatch 4,
        decide (Odd (univ.filter fun S : Finset EZ =>
          GZ.IsPathCover (m := 2) pZ u S ∧ GZ.IsHamiltonCycle Sᶜ ∧
          ((m₁ ∈ S ∧ m₂ ∉ S) ∨ (m₁ ∉ S ∧ m₂ ∈ S))).card) = DStar GZ pZ m₁ m₂ u := by
      intro u; unfold DStar
      exact congrArg (fun n => decide (Odd n))
        (card_eq_of_mem_iff _ _ fun S => by simp only [mem_filter, mem_univ, true_and])
    rw [hPStar_eq, decide_odd_eq_of_even_add hev_Tsplit, decide_odd_eq_of_even_add hev_symm,
      hjoin_eq, decide_odd_add, hDStar_dec u₁, hDStar_dec u₂]
  · -- Loop case (`¬ IsLoopFree pZ t`): `PStar = false`, and both `DStar u₁ = false`, `DStar u₂ = false`!
    have hPS : PStar GZ pZ m₁ m₂ t = false := by unfold PStar; simp [hlf]
    rw [hPS]
    have hloop : ∃ k : Fin 4, pZ k = pZ (t.mate k) := by
      by_contra hall; push Not at hall; exact hlf hall
    obtain ⟨k, hk⟩ := hloop
    have hD_zero : ∀ u : PerfMatch 4, u ≠ t → DStar GZ pZ m₁ m₂ u = false := by
      intro u hne
      unfold DStar
      rw [decide_eq_false_iff_not]
      have hEmpty : (univ.filter fun S : Finset EZ =>
          GZ.IsPathCover (m := 2) pZ u S ∧ GZ.IsHamiltonCycle Sᶜ ∧
          ((m₁ ∈ S ∧ m₂ ∉ S) ∨ (m₁ ∉ S ∧ m₂ ∈ S))) = ∅ := by
        rw [filter_eq_empty_iff]
        intro S _ ⟨hP, _, _⟩
        have hmate := hP.pair_of_coincident (t.ne_self k).symm hk
        have hconn_not : ¬ PerfMatch.MatchConnected u t := by
          intro hconn
          have hcomp : ∀ x : Fin 4, (PerfMatch.unionGraph u t).Reachable k x →
              x = k ∨ x = t.mate k := by
            intro x ⟨w⟩
            have hstep : ∀ a b : Fin 4, (PerfMatch.unionGraph u t).Adj a b →
                (a = k ∨ a = t.mate k) → (b = k ∨ b = t.mate k) := by
              intro a b hab ha
              rcases ha with rfl | rfl <;> rcases hab with rfl | rfl
              · exact Or.inr hmate
              · exact Or.inr rfl
              · exact Or.inl (by rw [← hmate, u.invol])
              · exact Or.inl (t.invol k)
            have hwalk : ∀ {a b : Fin 4} (q : (PerfMatch.unionGraph u t).Walk a b),
                (a = k ∨ a = t.mate k) → (b = k ∨ b = t.mate k) := by
              intro a b q; induction q with
              | nil => exact id
              | cons hab _ ih => intro ha; exact ih (hstep _ _ hab ha)
            exact hwalk w (Or.inl rfl)
          have hall4 : (univ : Finset (Fin 4)) ⊆ {k, t.mate k} := fun x _ => by
            rcases hcomp x (hconn k x) with rfl | rfl <;> simp
          have hle := card_le_card hall4
          have h4 : (univ : Finset (Fin 4)).card = 4 := by simp
          have h2 : ({k, t.mate k} : Finset (Fin 4)).card ≤ 2 := card_le_two
          omega
        exact hconn_not ((PerfMatch.matchConnected_fin4_iff u t).mpr hne)
      rw [hEmpty, card_empty]; simp
    rw [hD_zero u₁ h1, hD_zero u₂ h2]; rfl

lemma doubleMark_sum_zero (GZ : Multigraph VZ EZ) (hV : 3 ≤ Fintype.card VZ)
    (pZ : Fin 4 → VZ) (hdeg : ∀ v : VZ, GZ.deg univ v + Multigraph.portMult pZ v = 4)
    (m₁ m₂ : EZ) :
    xor (PStar GZ pZ m₁ m₂ matchI)
      (xor (PStar GZ pZ m₁ m₂ matchII) (PStar GZ pZ m₁ m₂ matchIII)) = false := by
  rw [doubleMark_parity_eq GZ hV pZ hdeg m₁ m₂ matchI matchII matchIII
        matchI_ne_matchII.symm matchI_ne_matchIII.symm matchII_ne_matchIII,
      doubleMark_parity_eq GZ hV pZ hdeg m₁ m₂ matchII matchI matchIII
        matchI_ne_matchII matchII_ne_matchIII.symm matchI_ne_matchIII,
      doubleMark_parity_eq GZ hV pZ hdeg m₁ m₂ matchIII matchI matchII
        matchI_ne_matchIII matchII_ne_matchIII matchI_ne_matchII]
  cases DStar GZ pZ m₁ m₂ matchI <;> cases DStar GZ pZ m₁ m₂ matchII <;>
    cases DStar GZ pZ m₁ m₂ matchIII <;> rfl

/-- Extracting a marked spanning 1-path from `P1 GZ pZ m t i = true`. -/
lemma path_of_P1_true {GZ : Multigraph VZ EZ} {pZ : Fin 4 → VZ} {m : EZ}
    {t : PerfMatch 4} {i : Fin 4} (hP1 : P1 GZ pZ m t i = true) :
    ∃ S : Finset EZ, GZ.IsPathCover (m := 1) (pZ ∘ pairEmb t i) matchFin2 S ∧ m ∈ S := by
  unfold P1 at hP1
  split_ifs at hP1 with hlf
  · have hodd := of_decide_eq_true hP1
    rcases hodd with ⟨k, hk⟩
    obtain ⟨D, hD⟩ := Finset.card_pos.mp (hk.symm ▸ (by omega : 0 < 2 * k + 1))
    rcases (mem_filter.mp hD).2 with ⟨hHam, C₁, C₂, hDeq, hei, hmC₁, hall2⟩
    subst hDeq
    have hord : (GZ.completeSide (m := 2) pZ t hlf).IsOrderedHamDecomp C₁ C₂ := hHam
    let e_i : {e : Sym2 (Fin 4) // e ∈ t.pairs} := ⟨s(i, t.mate i), mem_image_of_mem _ (mem_univ i)⟩
    let S₁ : Finset EZ := univ.filter fun e => Sum.inl e ∈ C₁
    have hι_match : ∀ k : Fin 2, t.mate (pairEmb t i k) = pairEmb t i (matchFin2.mate k) := by
      intro ⟨k, hk⟩
      by_cases h0 : k = 0
      · subst h0; simp [pairEmb, matchFin2]
      · have h1 : k = 1 := by omega
        subst h1; simp [pairEmb, matchFin2, t.invol]
    have hC₁_eq : C₁ = S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        ((univ : Finset (Fin 2)).image fun k =>
          ⟨s(pairEmb t i k, t.mate (pairEmb t i k)), mem_image_of_mem _ (mem_univ _)⟩).map
          ⟨Sum.inr, Sum.inr_injective⟩ := by
      have himg : ((univ : Finset (Fin 2)).image fun k =>
          (⟨s(pairEmb t i k, t.mate (pairEmb t i k)), mem_image_of_mem _ (mem_univ _)⟩ :
            {e : Sym2 (Fin 4) // e ∈ t.pairs})) = {e_i} := by
        ext x
        simp only [mem_image, mem_univ, true_and, mem_singleton, Subtype.ext_iff]
        constructor
        · rintro ⟨⟨k, hk⟩, hkx⟩; rw [← hkx]
          by_cases h0 : k = 0
          · subst h0; rfl
          · have h1 : k = 1 := by omega
            subst h1; simp [pairEmb, e_i, t.invol, Sym2.eq_swap]
        · intro hx; exact ⟨0, by simp [pairEmb, e_i, hx]⟩
      rw [himg]
      ext g
      rcases g with e | a
      · simp [S₁]
      · simp only [mem_union, mem_map, Function.Embedding.coeFn_mk, mem_singleton, reduceCtorEq,
          and_false, exists_false, false_or, exists_eq_left, Sum.inr.injEq]
        by_cases ha : a = e_i
        · subst ha; exact iff_of_true hei rfl
        · exact iff_of_false (fun hm => Finset.disjoint_left.mp hord.1 hm (hall2 a ha)) (Ne.symm ha)
    obtain ⟨μ', hP', _⟩ :=
      (GZ.completeSide_subset_isPathCover (m := 2) (r := 1) (by omega) pZ t hlf
        (pairEmb t i) matchFin2 hι_match S₁).mp (hC₁_eq ▸ hord.2.2.1)
    rw [perfMatch2_eq_matchFin2 μ'] at hP'
    exact ⟨S₁, hP', mem_filter.mpr ⟨mem_univ _, hmC₁⟩⟩

/-- Extracting a doubly-marked spanning 1-path on ONE of the two pairs of `t` from
`PStar GZ pZ m₁ m₂ t = true`. -/
lemma path_of_PStar_true {GZ : Multigraph VZ EZ} {pZ : Fin 4 → VZ} {m₁ m₂ : EZ}
    {t : PerfMatch 4} (hPS : PStar GZ pZ m₁ m₂ t = true) :
    ∃ (i : Fin 4) (S : Finset EZ),
      GZ.IsPathCover (m := 1) (pZ ∘ pairEmb t i) matchFin2 S ∧ m₁ ∈ S ∧ m₂ ∈ S := by
  unfold PStar at hPS
  split_ifs at hPS with hlf
  · have hodd := of_decide_eq_true hPS
    rcases hodd with ⟨k, hk⟩
    obtain ⟨D, hD⟩ := Finset.card_pos.mp (hk.symm ▸ (by omega : 0 < 2 * k + 1))
    rcases (mem_filter.mp hD).2 with ⟨hHam, C₁, C₂, hDeq, h0, hall2, hmarks⟩
    subst hDeq
    have hord : (GZ.completeSide (m := 2) pZ t hlf).IsOrderedHamDecomp C₁ C₂ := hHam
    obtain ⟨j, _, _, hpairs, hne_0j⟩ := pairs_fin4_eq t 0
    let e₀ : {e : Sym2 (Fin 4) // e ∈ t.pairs} := ⟨s(0, t.mate 0), mem_image_of_mem _ (mem_univ 0)⟩
    let e₁ : {e : Sym2 (Fin 4) // e ∈ t.pairs} := ⟨s(j, t.mate j), mem_image_of_mem _ (mem_univ j)⟩
    have he01 : e₁ ≠ e₀ := fun h => hne_0j (congrArg Subtype.val h).symm
    have huniv_pairs : (univ : Finset {e : Sym2 (Fin 4) // e ∈ t.pairs}) = {e₀, e₁} := by
      ext a
      simp only [mem_univ, mem_insert, mem_singleton, true_iff, Subtype.ext_iff]
      have ha : a.1 ∈ ({s(0, t.mate 0), s(j, t.mate j)} : Finset (Sym2 (Fin 4))) := hpairs ▸ a.2
      simpa [e₀, e₁] using ha
    have hextract : ∀ (idx : Fin 4) (C : Finset (Sum EZ {e : Sym2 (Fin 4) // e ∈ t.pairs})),
        (GZ.completeSide (m := 2) pZ t hlf).IsHamiltonCycle C →
        Sum.inr ⟨s(idx, t.mate idx), mem_image_of_mem _ (mem_univ idx)⟩ ∈ C →
        (∀ a : {e : Sym2 (Fin 4) // e ∈ t.pairs},
          a ≠ ⟨s(idx, t.mate idx), mem_image_of_mem _ (mem_univ idx)⟩ → Sum.inr a ∉ C) →
        Sum.inl m₁ ∈ C → Sum.inl m₂ ∈ C →
        ∃ S : Finset EZ, GZ.IsPathCover (m := 1) (pZ ∘ pairEmb t idx) matchFin2 S ∧ m₁ ∈ S ∧ m₂ ∈ S := by
      intro idx C hC hidx hother hm1 hm2
      let e_idx : {e : Sym2 (Fin 4) // e ∈ t.pairs} :=
        ⟨s(idx, t.mate idx), mem_image_of_mem _ (mem_univ idx)⟩
      let S : Finset EZ := univ.filter fun e => Sum.inl e ∈ C
      have hι_match : ∀ k : Fin 2, t.mate (pairEmb t idx k) = pairEmb t idx (matchFin2.mate k) := by
        intro ⟨k, hk⟩
        by_cases h0k : k = 0
        · subst h0k; simp [pairEmb, matchFin2]
        · have h1k : k = 1 := by omega
          subst h1k; simp [pairEmb, matchFin2, t.invol]
      have hC_eq : C = S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          ((univ : Finset (Fin 2)).image fun k =>
            ⟨s(pairEmb t idx k, t.mate (pairEmb t idx k)), mem_image_of_mem _ (mem_univ _)⟩).map
            ⟨Sum.inr, Sum.inr_injective⟩ := by
        have himg : ((univ : Finset (Fin 2)).image fun k =>
            (⟨s(pairEmb t idx k, t.mate (pairEmb t idx k)), mem_image_of_mem _ (mem_univ _)⟩ :
              {e : Sym2 (Fin 4) // e ∈ t.pairs})) = {e_idx} := by
          ext x
          simp only [mem_image, mem_univ, true_and, mem_singleton, Subtype.ext_iff]
          constructor
          · rintro ⟨⟨k, hk⟩, hkx⟩; rw [← hkx]
            by_cases h0k : k = 0
            · subst h0k; rfl
            · have h1k : k = 1 := by omega
              subst h1k; simp [pairEmb, e_idx, t.invol, Sym2.eq_swap]
          · intro hx; exact ⟨0, by simp [pairEmb, e_idx, hx]⟩
        rw [himg]
        ext g
        rcases g with e | a
        · simp [S]
        · simp only [mem_union, mem_map, Function.Embedding.coeFn_mk, mem_singleton, reduceCtorEq,
            and_false, exists_false, false_or, exists_eq_left, Sum.inr.injEq]
          by_cases ha : a = e_idx
          · subst ha; exact iff_of_true hidx rfl
          · exact iff_of_false (hother a ha) (Ne.symm ha)
      obtain ⟨μ', hP', _⟩ :=
        (GZ.completeSide_subset_isPathCover (m := 2) (r := 1) (by omega) pZ t hlf
          (pairEmb t idx) matchFin2 hι_match S).mp (hC_eq ▸ hC)
      rw [perfMatch2_eq_matchFin2 μ'] at hP'
      exact ⟨S, hP', mem_filter.mpr ⟨mem_univ _, hm1⟩, mem_filter.mpr ⟨mem_univ _, hm2⟩⟩
    rcases hmarks with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩
    · obtain ⟨S, hP, h1, h2⟩ := hextract 0 C₁ hord.2.2.1 h0
        (fun a ha hm => Finset.disjoint_left.mp hord.1 hm (hall2 a ha)) hm1 hm2
      exact ⟨0, S, hP, h1, h2⟩
    · have h1C₂ : Sum.inr e₁ ∈ C₂ := hall2 e₁ he01
      obtain ⟨S, hP, h1, h2⟩ := hextract j C₂ hord.2.2.2 h1C₂
        (fun a ha hm => by
          have ha0 : a = e₀ := by
            have : a ∈ ({e₀, e₁} : Finset _) := by rw [← huniv_pairs]; exact mem_univ a
            simp only [mem_insert, mem_singleton] at this
            exact this.resolve_right ha
          exact Finset.disjoint_left.mp hord.1 (ha0 ▸ h0) hm)
        hm1 hm2
      exact ⟨j, S, hP, h1, h2⟩

end ArmParities

/-! ### Four-cut graph decomposition structure -/

section FourCutGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A Hamilton cycle crosses every proper nonempty cut a positive even number of times. -/
lemma hamilton_cut_size (G : SimpleGraph V) {C : Finset (Sym2 V)} {X : Finset V}
    (hC : IsHamiltonCycleEdges G C) (hx : X.Nonempty) (hy : Xᶜ.Nonempty) :
    2 ≤ (C ∩ cutEdges G X).card ∧ (C ∩ cutEdges G X).card % 2 = 0 := by
  let MC := simpleSubMultigraph G C hC.1
  have hsub := MC.sum_deg_subset univ X
  have hdeg2 : ∀ v ∈ X, MC.deg univ v = 2 := fun v _ => by
    rw [simpleSubMultigraph_deg]
    have hmap : (univ : Finset {e : Sym2 V // e ∈ C}).map ⟨Subtype.val, Subtype.val_injective⟩ = C := by
      ext e; simp
    rw [hmap]; exact hC.2.2 v
  rw [sum_congr rfl hdeg2, sum_const, smul_eq_mul, mul_comm] at hsub
  have hcut_C : (univ.filter fun e : {e : Sym2 V // e ∈ C} =>
      (univ.filter fun x : V => x ∈ X ∧ x ∈ MC.ends e).card = 1).card = (C ∩ cutEdges G X).card := by
    refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro e he
      have hc1 : (univ.filter fun x : V => x ∈ X ∧ x ∈ e.1).card = 1 := (mem_filter.mp he).2
      rcases MC.exists_ends_pair e with ⟨a, b, hab, hend⟩
      change e.1 = s(a, b) at hend
      have hF : e.1 ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (hC.1 e.1 e.2)
      by_cases ha : a ∈ X <;> by_cases hb : b ∈ X
      · have hs : (univ.filter fun x : V => x ∈ X ∧ x ∈ e.1) = {a, b} := by
          ext x; simp only [mem_filter, mem_univ, true_and, hend, Sym2.mem_iff, mem_insert, mem_singleton]
          exact ⟨fun h => h.2, fun h => by rcases h with rfl | rfl <;> exact ⟨‹_›, by simp⟩⟩
        rw [hs, card_pair hab] at hc1; omega
      · exact mem_inter.mpr ⟨e.2, mem_filter.mpr ⟨hF, ⟨a, ha, by simp [hend]⟩, ⟨b, mem_compl.mpr hb, by simp [hend]⟩⟩⟩
      · exact mem_inter.mpr ⟨e.2, mem_filter.mpr ⟨hF, ⟨b, hb, by simp [hend]⟩, ⟨a, mem_compl.mpr ha, by simp [hend]⟩⟩⟩
      · have hs : (univ.filter fun x : V => x ∈ X ∧ x ∈ e.1) = ∅ := by
          ext x; simp only [mem_filter, mem_univ, true_and, hend, Sym2.mem_iff, notMem_empty, iff_false]
          rintro ⟨hx, rfl | rfl⟩ <;> contradiction
        rw [hs, card_empty] at hc1; omega
    · intro e he
      rcases mem_inter.mp he with ⟨heC, heK⟩
      rcases mem_filter.mp heK with ⟨_, ⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩
      have hab : a ≠ b := fun h => (mem_compl.mp hb) (h ▸ ha)
      have hend : e = s(a, b) := by
        have h1 := MC.ends_eq_mk_other ⟨e, heC⟩ a hae
        change e = s(a, _) at h1
        rw [h1, Sym2.mem_iff] at hbe
        rw [h1, (hbe.resolve_left hab.symm).symm]
      refine ⟨⟨e, heC⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      have hs : (univ.filter fun x : V => x ∈ X ∧ x ∈ MC.ends ⟨e, heC⟩) = {a} := by
        ext x; simp only [mem_filter, mem_univ, true_and, MC, simpleSubMultigraph, hend,
          Sym2.mem_iff, mem_singleton]
        constructor
        · rintro ⟨hx, rfl | rfl⟩
          · rfl
          · exact absurd hx (mem_compl.mp hb)
        · rintro rfl; exact ⟨ha, Or.inl rfl⟩
      rw [hs, card_singleton]
  rw [hcut_C] at hsub
  have hpos : 0 < (C ∩ cutEdges G X).card := by
    obtain ⟨x₀, hx₀⟩ := hx
    obtain ⟨y₀, hy₀⟩ := hy
    rcases hC.2.1 x₀ y₀ with ⟨w⟩
    have hfind : ∀ {a b : V} (q : (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).Walk a b),
        a ∈ X → b ∈ Xᶜ → ∃ e ∈ C ∩ cutEdges G X, True := by
      intro a b q
      induction q with
      | nil => intro ha hb; exact absurd ha (mem_compl.mp hb)
      | @cons u v z huv _ ih =>
        intro hu hz
        by_cases hv : v ∈ X
        · exact ih hv hz
        · have heC : s(u, v) ∈ C := by rw [SimpleGraph.fromEdgeSet_adj] at huv; exact huv.1
          have heF : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (hC.1 _ heC)
          exact ⟨s(u, v), mem_inter.mpr ⟨heC, mem_filter.mpr ⟨heF, ⟨u, hu, by simp⟩,
            ⟨v, mem_compl.mpr hv, by simp⟩⟩⟩, trivial⟩
    obtain ⟨e, he, _⟩ := hfind w hx₀ hy₀
    exact Finset.card_pos.mpr ⟨e, he⟩
  omega

/-- Structural facts for a 4-edge cut `(X, Xᶜ)` (`2 ≤ |X|`, `2 ≤ |Xᶜ|`) in a finite simple
4-regular graph decomposing into edge-disjoint Hamilton cycles `R` and `B`:
- `R ∪ B = G.edgeFinset`,
- `4 ≤ X.card` and `4 ≤ Xᶜ.card`,
- `R` and `B` each use exactly 2 of the 4 cut edges,
- Both red ports on `X` are distinct (`pX 0 ≠ pX 1`), both blue ports on `X` are distinct
  (`pX 2 ≠ pX 3`), and symmetrically on `Xᶜ`, so `matchI = 01|23` is ALWAYS loop-free on both
  sides. -/
lemma fourCut_decomp_edges (G : SimpleGraph V) (hreg : IsFourRegularSimple G)
    {R B : Finset (Sym2 V)} {X : Finset V}
    (hR : IsHamiltonCycleEdges G R) (hB : IsHamiltonCycleEdges G B)
    (hdisj : Disjoint R B) (hX2 : 2 ≤ X.card) (hXc2 : 2 ≤ Xᶜ.card)
    (hcut4 : (cutEdges G X).card = 4) :
    R ∪ B = G.edgeFinset ∧
    4 ≤ X.card ∧ 4 ≤ Xᶜ.card ∧
    (R ∩ cutEdges G X).card = 2 ∧ (B ∩ cutEdges G X).card = 2 ∧
    (∀ v ∈ X, edgeSetDeg (internalEdges G X) v + edgeSetDeg (cutEdges G X) v = 4) ∧
    (∀ v ∈ Xᶜ, edgeSetDeg (internalEdges G Xᶜ) v + edgeSetDeg (cutEdges G X) v = 4) := by
  have hsub_G : R ∪ B ⊆ G.edgeFinset := by
    intro e he
    rcases mem_union.mp he with hRe | hBe
    · exact SimpleGraph.mem_edgeFinset.mpr (hR.1 e hRe)
    · exact SimpleGraph.mem_edgeFinset.mpr (hB.1 e hBe)
  have hdeg_union : ∀ v : V, edgeSetDeg (R ∪ B) v = 4 := by
    intro v
    unfold edgeSetDeg
    rw [filter_union, card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _)),
      hR.2.2 v, hB.2.2 v]
  have hunion : R ∪ B = G.edgeFinset := by
    by_contra hne
    obtain ⟨e, heG, henot⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_G, hne⟩)
    have heS : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp heG
    rcases (Multigraph.ofSimpleGraph G).exists_ends_pair ⟨e, heS⟩ with ⟨v, _, _, hend⟩
    change e = s(v, _) at hend
    have hlt : edgeSetDeg (R ∪ B) v < edgeSetDeg G.edgeFinset v := by
      unfold edgeSetDeg
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset_filter _ hsub_G, ?_⟩)
      intro hEq
      have hm : e ∈ (R ∪ B).filter fun e => v ∈ e := by
        rw [hEq]; exact mem_filter.mpr ⟨heG, by simp [hend]⟩
      exact henot (mem_filter.mp hm).1
    rw [hdeg_union v, edgeSetDeg_edgeFinset, hreg v] at hlt
    omega
  -- Degree identity on any side `Z`: `deg (internalEdges G Z) v + deg (cutEdges G Z) v = 4`.
  have hdeg_side : ∀ (Z : Finset V) (v : V), v ∈ Z →
      edgeSetDeg (internalEdges G Z) v + edgeSetDeg (cutEdges G Z) v = 4 := by
    intro Z v hvZ
    unfold edgeSetDeg
    have hd : Disjoint ((internalEdges G Z).filter fun e => v ∈ e)
        ((cutEdges G Z).filter fun e => v ∈ e) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases (mem_filter.mp (mem_filter.mp h2).1).2.2 with ⟨y, hyZc, hye⟩
      exact (mem_compl.mp hyZc) ((mem_filter.mp (mem_filter.mp h1).1).2 y hye)
    have hu : ((internalEdges G Z).filter fun e => v ∈ e) ∪
        ((cutEdges G Z).filter fun e => v ∈ e) = G.edgeFinset.filter fun e => v ∈ e := by
      ext e
      simp only [mem_union, mem_filter, internalEdges, cutEdges]
      constructor
      · rintro (⟨⟨heG, _⟩, hv⟩ | ⟨⟨heG, _⟩, hv⟩) <;> exact ⟨heG, hv⟩
      · rintro ⟨heG, hv⟩
        have heS : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp heG
        rcases (Multigraph.ofSimpleGraph G).exists_ends_pair ⟨e, heS⟩ with ⟨a, b, _, hend⟩
        change e = s(a, b) at hend
        have hvab : v = a ∨ v = b := by rw [hend, Sym2.mem_iff] at hv; exact hv
        by_cases ha : a ∈ Z <;> by_cases hb : b ∈ Z
        · left; refine ⟨⟨heG, fun y hy => ?_⟩, hv⟩
          rw [hend, Sym2.mem_iff] at hy; rcases hy with rfl | rfl <;> assumption
        · right; exact ⟨⟨heG, ⟨a, ha, by simp [hend]⟩, ⟨b, mem_compl.mpr hb, by simp [hend]⟩⟩, hv⟩
        · right; exact ⟨⟨heG, ⟨b, hb, by simp [hend]⟩, ⟨a, mem_compl.mpr ha, by simp [hend]⟩⟩, hv⟩
        · rcases hvab with rfl | rfl <;> contradiction
    rw [← card_union_of_disjoint hd, hu]
    change edgeSetDeg G.edgeFinset v = 4
    rw [edgeSetDeg_edgeFinset, hreg v]
  have hcut_sym : cutEdges G Xᶜ = cutEdges G X := by
    ext e; simp only [cutEdges, mem_filter, compl_compl]; tauto
  -- Prove `4 ≤ Z.card` for any `Z` with `2 ≤ Z.card` and `(cutEdges G Z).card = 4`:
  -- `4 * |Z| = 2 * |internalEdges G Z| + 4`, while in a simple graph `2 * |internalEdges G Z| ≤ |Z| * (|Z| - 1)`.
  have hge4 : ∀ Z : Finset V, 2 ≤ Z.card → (cutEdges G Z).card = 4 → 4 ≤ Z.card := by
    intro Z hZ2 hcutZ
    have hsum4 : ∑ v ∈ Z, edgeSetDeg G.edgeFinset v = 4 * Z.card := by
      rw [sum_congr rfl fun v _ => by rw [edgeSetDeg_edgeFinset, hreg v], sum_const, smul_eq_mul, mul_comm]
    -- Use `Multigraph.sum_deg_subset` on `Multigraph.ofSimpleGraph G`!
    let MG := Multigraph.ofSimpleGraph G
    have hsub := MG.sum_deg_subset univ Z
    have hdeg_eq : ∀ v ∈ Z, MG.deg univ v = edgeSetDeg G.edgeFinset v := fun v _ => by
      unfold Multigraph.deg Multigraph.incEdges edgeSetDeg
      refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro e he; exact mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr e.2, (mem_filter.mp he).2⟩
      · intro e he
        rcases mem_filter.mp he with ⟨heF, hv⟩
        exact ⟨⟨e, SimpleGraph.mem_edgeFinset.mp heF⟩, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩
    rw [sum_congr rfl hdeg_eq, hsum4] at hsub
    have hcut_eq : (univ.filter fun e : {e : Sym2 V // e ∈ G.edgeSet} =>
        (univ.filter fun x : V => x ∈ Z ∧ x ∈ MG.ends e).card = 1).card = (cutEdges G Z).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro e he
        have hc1 : (univ.filter fun x : V => x ∈ Z ∧ x ∈ e.1).card = 1 := (mem_filter.mp he).2
        rcases MG.exists_ends_pair e with ⟨a, b, hab, hend⟩
        change e.1 = s(a, b) at hend
        have hF : e.1 ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr e.2
        by_cases ha : a ∈ Z <;> by_cases hb : b ∈ Z
        · have hs : (univ.filter fun x : V => x ∈ Z ∧ x ∈ e.1) = {a, b} := by
            ext x; simp only [mem_filter, mem_univ, true_and, hend, Sym2.mem_iff, mem_insert, mem_singleton]
            exact ⟨fun h => h.2, fun h => by rcases h with rfl | rfl <;> exact ⟨‹_›, by simp⟩⟩
          rw [hs, card_pair hab] at hc1; omega
        · exact mem_filter.mpr ⟨hF, ⟨a, ha, by simp [hend]⟩, ⟨b, mem_compl.mpr hb, by simp [hend]⟩⟩
        · exact mem_filter.mpr ⟨hF, ⟨b, hb, by simp [hend]⟩, ⟨a, mem_compl.mpr ha, by simp [hend]⟩⟩
        · have hs : (univ.filter fun x : V => x ∈ Z ∧ x ∈ e.1) = ∅ := by
            ext x; simp only [mem_filter, mem_univ, true_and, hend, Sym2.mem_iff, notMem_empty, iff_false]
            rintro ⟨hx, rfl | rfl⟩ <;> contradiction
          rw [hs, card_empty] at hc1; omega
      · intro e he
        rcases mem_filter.mp he with ⟨heF, ⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩
        have heS : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp heF
        have hab : a ≠ b := fun h => (mem_compl.mp hb) (h ▸ ha)
        have hend : e = s(a, b) := by
          have h1 := MG.ends_eq_mk_other ⟨e, heS⟩ a hae
          change e = s(a, _) at h1
          rw [h1, Sym2.mem_iff] at hbe
          rw [h1, (hbe.resolve_left hab.symm).symm]
        refine ⟨⟨e, heS⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
        have hs : (univ.filter fun x : V => x ∈ Z ∧ x ∈ MG.ends ⟨e, heS⟩) = {a} := by
          ext x; simp only [mem_filter, mem_univ, true_and, MG, Multigraph.ofSimpleGraph, hend,
            Sym2.mem_iff, mem_singleton]
          constructor
          · rintro ⟨hx, rfl | rfl⟩
            · rfl
            · exact absurd hx (mem_compl.mp hb)
          · rintro rfl; exact ⟨ha, Or.inl rfl⟩
        rw [hs, card_singleton]
    have hint_le : 2 * (univ.filter fun e : {e : Sym2 V // e ∈ G.edgeSet} =>
        ∀ x ∈ MG.ends e, x ∈ Z).card ≤ Z.card * (Z.card - 1) := by
      have hle_sum : 2 * (univ.filter fun e : {e : Sym2 V // e ∈ G.edgeSet} =>
          ∀ x ∈ MG.ends e, x ∈ Z).card ≤ ∑ v ∈ Z, (Z.erase v).card := by
        -- Compare with `edgeSetDeg (internalEdges G Z) v ≤ (Z.erase v).card`.
        have hsum_int : ∑ v ∈ Z, edgeSetDeg (internalEdges G Z) v =
            2 * (univ.filter fun e : {e : Sym2 V // e ∈ G.edgeSet} => ∀ x ∈ MG.ends e, x ∈ Z).card := by
          have hsum_deg := hdeg_side Z
          have hcut_sum : ∑ v ∈ Z, edgeSetDeg (cutEdges G Z) v = (cutEdges G Z).card := by
            unfold edgeSetDeg
            have hcomm : ∑ v ∈ Z, ((cutEdges G Z).filter fun e => v ∈ e).card =
                ∑ e ∈ cutEdges G Z, (Z.filter fun v => v ∈ e).card := by
              simp_rw [card_filter]; exact sum_comm
            rw [hcomm]
            have h1 : ∀ e ∈ cutEdges G Z, (Z.filter fun v => v ∈ e).card = 1 := by
              intro e he
              rcases mem_filter.mp he with ⟨heF, ⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩
              have heS := SimpleGraph.mem_edgeFinset.mp heF
              have hab : a ≠ b := fun h => (mem_compl.mp hb) (h ▸ ha)
              have hend : e = s(a, b) := by
                have h1 := MG.ends_eq_mk_other ⟨e, heS⟩ a hae
                change e = s(a, _) at h1
                rw [h1, Sym2.mem_iff] at hbe
                rw [h1, (hbe.resolve_left hab.symm).symm]
              have hs : (Z.filter fun v => v ∈ e) = {a} := by
                ext x; simp only [mem_filter, hend, Sym2.mem_iff, mem_singleton]
                constructor
                · rintro ⟨hx, rfl | rfl⟩
                  · rfl
                  · exact absurd hx (mem_compl.mp hb)
                · rintro rfl; exact ⟨ha, Or.inl rfl⟩
              rw [hs, card_singleton]
            rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one]
          have hadd : (∑ v ∈ Z, edgeSetDeg (internalEdges G Z) v) + ∑ v ∈ Z, edgeSetDeg (cutEdges G Z) v =
              4 * Z.card := by
            rw [← sum_add_distrib, sum_congr rfl fun v hv => hsum_deg v hv, sum_const, smul_eq_mul, mul_comm]
          rw [hcut_eq] at hsub
          omega
        rw [← hsum_int]
        have hle_pt : ∀ v ∈ Z, edgeSetDeg (internalEdges G Z) v ≤ (Z.erase v).card := by
          intro v _
          unfold edgeSetDeg
          refine Finset.card_le_card_of_injOn
            (fun e => if h : e ∈ G.edgeSet ∧ v ∈ e then MG.other ⟨e, h.1⟩ v h.2 else v)
            ?_ ?_
          · intro e he
            rcases mem_filter.mp (Finset.mem_coe.mp he) with ⟨heI, hve⟩
            have heS : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (mem_filter.mp heI).1
            simp only [heS, hve, and_self, ↓reduceDIte]
            exact mem_erase.mpr ⟨MG.other_ne ⟨e, heS⟩ v hve,
              (mem_filter.mp heI).2 _ (MG.other_mem ⟨e, heS⟩ v hve)⟩
          · intro e₁ he₁ e₂ he₂ hEq
            rcases mem_filter.mp (Finset.mem_coe.mp he₁) with ⟨heI₁, hve₁⟩
            rcases mem_filter.mp (Finset.mem_coe.mp he₂) with ⟨heI₂, hve₂⟩
            have heS₁ : e₁ ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (mem_filter.mp heI₁).1
            have heS₂ : e₂ ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (mem_filter.mp heI₂).1
            simp only [heS₁, hve₁, heS₂, hve₂, and_self, ↓reduceDIte] at hEq
            have h1 := MG.ends_eq_mk_other ⟨e₁, heS₁⟩ v hve₁
            have h2 := MG.ends_eq_mk_other ⟨e₂, heS₂⟩ v hve₂
            change e₁ = s(v, _) at h1; change e₂ = s(v, _) at h2
            rw [h1, h2, hEq]
        have hsum_mono : ∀ (S : Finset V) (f g : V → ℕ), (∀ v ∈ S, f v ≤ g v) →
            ∑ v ∈ S, f v ≤ ∑ v ∈ S, g v := by
          intro S f g
          induction S using Finset.induction_on with
          | empty => intro _; simp
          | insert a s ha ih =>
            intro hle
            rw [sum_insert ha, sum_insert ha]
            exact Nat.add_le_add (hle a (mem_insert_self a s))
              (ih fun v hv => hle v (mem_insert_of_mem hv))
        exact hsum_mono Z _ _ hle_pt
      have hsum_er : ∑ v ∈ Z, (Z.erase v).card = Z.card * (Z.card - 1) := by
        rw [sum_congr rfl fun v hv => card_erase_of_mem hv, sum_const, smul_eq_mul]
      exact hle_sum.trans_eq hsum_er
    rw [hcut_eq, hcutZ] at hsub
    -- Now `4 * |Z| = 2 * |E_Z| + 4` and `2 * |E_Z| ≤ |Z| * (|Z| - 1)`, so `4 * |Z| - 4 ≤ |Z| * (|Z| - 1)`,
    -- forcing `|Z| ≥ 4` (for `|Z| = 2`: `4 ≤ 2`, false; for `|Z| = 3`: `8 ≤ 6`, false)!
    by_contra hlt4
    have hcases : Z.card = 2 ∨ Z.card = 3 := by omega
    rcases hcases with h2 | h3
    · rw [h2] at hsub hint_le; omega
    · rw [h3] at hsub hint_le; omega
  have hX4 : 4 ≤ X.card := hge4 X hX2 hcut4
  have hXc4 : 4 ≤ Xᶜ.card := hge4 Xᶜ hXc2 ((congrArg Finset.card hcut_sym).trans hcut4)
  have hx := Finset.card_pos.mp (by omega : 0 < X.card)
  have hy := Finset.card_pos.mp (by omega : 0 < Xᶜ.card)
  have hR_ge2 := (hamilton_cut_size G hR hx hy).1
  have hB_ge2 := (hamilton_cut_size G hB hx hy).1
  have hdisj_cut : Disjoint (R ∩ cutEdges G X) (B ∩ cutEdges G X) :=
    hdisj.mono inter_subset_left inter_subset_left
  have hunion_cut : (R ∩ cutEdges G X) ∪ (B ∩ cutEdges G X) = cutEdges G X := by
    rw [← union_inter_distrib_right, hunion,
      Finset.inter_eq_right.mpr (show cutEdges G X ⊆ G.edgeFinset from fun e he => (mem_filter.mp he).1)]
  have hsum_cut : (R ∩ cutEdges G X).card + (B ∩ cutEdges G X).card = 4 := by
    rw [← card_union_of_disjoint hdisj_cut, hunion_cut, hcut4]
  exact ⟨hunion, hX4, hXc4, by omega, by omega, hdeg_side X,
    fun v hv => hcut_sym ▸ hdeg_side Xᶜ v hv⟩

/-- Canonical 4-cut port-labeling bundle: given a 4-cut `(X, Xᶜ)` in `G = R ∪ B`, produces
`pX : Fin 4 → {v // v ∈ X}` and `pY : Fin 4 → {v // v ∈ Xᶜ}` where `0, 1` are the two red cut
edges and `2, 3` are the two blue cut edges, together with all arm path-cover, loop-free, and
degree identities. -/
structure FourCutSetup (G : SimpleGraph V) (R B : Finset (Sym2 V)) (X : Finset V) where
  vX : {v : V // v ∈ X}
  vY : {v : V // v ∈ Xᶜ}
  pX : Fin 4 → {v : V // v ∈ X}
  pY : Fin 4 → {v : V // v ∈ Xᶜ}
  hc_edge : ∀ k : Fin 4, s((pX k).1, (pY k).1) ∈ G.edgeSet
  hc_inj : Function.Injective (fun k : Fin 4 => s((pX k).1, (pY k).1))
  hcut_img : cutEdges G X = univ.image fun k : Fin 4 => s((pX k).1, (pY k).1)
  hR_cut : R ∩ cutEdges G X = {s((pX 0).1, (pY 0).1), s((pX 1).1, (pY 1).1)}
  hB_cut : B ∩ cutEdges G X = {s((pX 2).1, (pY 2).1), s((pX 3).1, (pY 3).1)}
  hX4 : 4 ≤ Fintype.card {v : V // v ∈ X}
  hY4 : 4 ≤ Fintype.card {v : V // v ∈ Xᶜ}
  hGX_deg : ∀ x : {v : V // v ∈ X},
    (sideMultigraph G X (internalEdges G X) (Subset.refl _) vX).deg univ x +
      Multigraph.portMult pX x = 4
  hGY_deg : ∀ y : {v : V // v ∈ Xᶜ},
    (sideMultigraph G Xᶜ (internalEdges G Xᶜ) (Subset.refl _) vY).deg univ y +
      Multigraph.portMult pY y = 4
  hRX_cov : (sideMultigraph G X (internalEdges G X) (Subset.refl _) vX).IsPathCover (m := 1)
    (pX ∘ pairEmb matchI 0) matchFin2 (univ.filter fun e => e.1 ∈ R)
  hRY_cov : (sideMultigraph G Xᶜ (internalEdges G Xᶜ) (Subset.refl _) vY).IsPathCover (m := 1)
    (pY ∘ pairEmb matchI 0) matchFin2 (univ.filter fun e => e.1 ∈ R)
  hBX_cov : (sideMultigraph G X (internalEdges G X) (Subset.refl _) vX).IsPathCover (m := 1)
    (pX ∘ pairEmb matchI 2) matchFin2 (univ.filter fun e => e.1 ∈ B)
  hBY_cov : (sideMultigraph G Xᶜ (internalEdges G Xᶜ) (Subset.refl _) vY).IsPathCover (m := 1)
    (pY ∘ pairEmb matchI 2) matchFin2 (univ.filter fun e => e.1 ∈ B)
  hRX_compl : (univ.filter fun e : {e : Sym2 V // e ∈ internalEdges G X} => e.1 ∈ R)ᶜ =
    univ.filter fun e => e.1 ∈ B
  hRY_compl : (univ.filter fun e : {e : Sym2 V // e ∈ internalEdges G Xᶜ} => e.1 ∈ R)ᶜ =
    univ.filter fun e => e.1 ∈ B
  hlf_X : Multigraph.IsLoopFree pX matchI
  hlf_Y : Multigraph.IsLoopFree pY matchI

/-- Helper: a spanning 1-path on `≥ 2` vertices cannot have coincident endpoints. -/
private lemma endpoints_ne_of_onePathCover {VZ EZ : Type*} [Fintype VZ] [DecidableEq VZ]
    [DecidableEq EZ] {GZ : Multigraph VZ EZ} {q : Fin 2 → VZ} {S : Finset EZ}
    (hV2 : 2 ≤ Fintype.card VZ) (hP : GZ.IsPathCover (m := 1) q matchFin2 S) :
    q 0 ≠ q 1 := by
  intro hEq
  have hpm2 : Multigraph.portMult q (q 0) = 2 := by
    unfold Multigraph.portMult
    have hs : (univ.filter fun i : Fin 2 => q i = q 0) = univ := by
      ext ⟨k, hk⟩; simp only [mem_filter, mem_univ, true_and, iff_true]
      match k, hk with | 0, _ => rfl | 1, _ => exact hEq.symm
    rw [hs, card_univ, Fintype.card_fin]
  have hdeg0 : GZ.deg S (q 0) = 0 := by have := hP.1 (q 0); omega
  obtain ⟨v, hv⟩ : ∃ v : VZ, v ≠ q 0 := by
    obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp (by rw [card_univ]; omega : 1 < (univ : Finset VZ).card)
    by_cases ha : a = q 0
    · exact ⟨b, fun h => hab (ha.trans h.symm)⟩
    · exact ⟨a, ha⟩
  obtain ⟨i, hi⟩ := hP.2.2 v
  have hqi : q i = q 0 := by
    rcases i with ⟨k, hk⟩; match k, hk with | 0, _ => rfl | 1, _ => exact hEq.symm
  rw [hqi] at hi
  rcases hi.symm with ⟨w⟩
  cases w with
  | nil => exact hv rfl
  | @cons _ u _ huv _ =>
    obtain ⟨e, heS, heend⟩ := (GZ.adj_toSimpleGraph_iff S (q 0) u).mp huv
    exact (GZ.deg_eq_zero_iff.mp hdeg0 e heS) (by simp [heend])

/-- Build `FourCutSetup` from the raw `SimpleGraph` hypotheses (putting any chosen red cut edge
`mCut` at label `0` when specified!). -/
noncomputable def mkFourCutSetup (G : SimpleGraph V) (hreg : IsFourRegularSimple G)
    {R B : Finset (Sym2 V)} {X : Finset V}
    (hR : IsHamiltonCycleEdges G R) (hB : IsHamiltonCycleEdges G B)
    (hdisj : Disjoint R B) (hX2 : 2 ≤ X.card) (hXc2 : 2 ≤ Xᶜ.card)
    (hcut4 : (cutEdges G X).card = 4)
    (e0_opt : Option {e : Sym2 V // e ∈ R ∩ cutEdges G X}) :
    Σ' s : FourCutSetup G R B X,
      ∀ e0, e0_opt = some e0 → s((s.pX 0).1, (s.pY 0).1) = e0.1 := by
  obtain ⟨hunion, hX4, hXc4, hR2, hB2, hdegX4, hdegY4⟩ :=
    fourCut_decomp_edges G hreg hR hB hdisj hX2 hXc2 hcut4
  have hvX_ex : ∃ v, v ∈ X := Finset.card_pos.mp (by omega : 0 < X.card)
  have hvY_ex : ∃ v, v ∈ Xᶜ := Finset.card_pos.mp (by omega : 0 < Xᶜ.card)
  let vX : {v : V // v ∈ X} := ⟨Classical.choose hvX_ex, Classical.choose_spec hvX_ex⟩
  let vY : {v : V // v ∈ Xᶜ} := ⟨Classical.choose hvY_ex, Classical.choose_spec hvY_ex⟩
  -- Pick the 2 red cut edges `(r₀, r₁)` (honoring `e0_opt` if `some`) and 2 blue cut edges `(b₀, b₁)`.
  have hr_pair : ∃ r₀ r₁ : Sym2 V, r₀ ≠ r₁ ∧ R ∩ cutEdges G X = {r₀, r₁} ∧
      ∀ e0, e0_opt = some e0 → r₀ = e0.1 := by
    cases e0_opt with
    | none =>
      obtain ⟨r₀, r₁, hne, hp⟩ := Finset.card_eq_two.mp hR2
      exact ⟨r₀, r₁, hne, hp, fun _ h => nomatch h⟩
    | some e0 =>
      have hcard1 : ((R ∩ cutEdges G X).erase e0.1).card = 1 := by
        have := card_erase_add_one e0.2; omega
      obtain ⟨r₁, hr₁⟩ := Finset.card_eq_one.mp hcard1
      have hr₁_mem : r₁ ∈ (R ∩ cutEdges G X).erase e0.1 := by rw [hr₁]; exact mem_singleton_self r₁
      refine ⟨e0.1, r₁, (mem_erase.mp hr₁_mem).1.symm, ?_, fun _ h => by cases h; rfl⟩
      exact (insert_erase e0.2).symm.trans (by rw [hr₁])
  have hb_pair : ∃ b₀ b₁ : Sym2 V, b₀ ≠ b₁ ∧ B ∩ cutEdges G X = {b₀, b₁} :=
    Finset.card_eq_two.mp hB2
  let r₀ : Sym2 V := Classical.choose hr_pair
  let r₁ : Sym2 V := Classical.choose (Classical.choose_spec hr_pair)
  have hr_spec := Classical.choose_spec (Classical.choose_spec hr_pair)
  have hr_ne : r₀ ≠ r₁ := hr_spec.1
  have hr_eq : R ∩ cutEdges G X = {r₀, r₁} := hr_spec.2.1
  have hr0_spec : ∀ e0, e0_opt = some e0 → r₀ = e0.1 := hr_spec.2.2
  let b₀ : Sym2 V := Classical.choose hb_pair
  let b₁ : Sym2 V := Classical.choose (Classical.choose_spec hb_pair)
  have hb_spec := Classical.choose_spec (Classical.choose_spec hb_pair)
  have hb_ne : b₀ ≠ b₁ := hb_spec.1
  have hb_eq : B ∩ cutEdges G X = {b₀, b₁} := hb_spec.2
  let cFun : Fin 4 → Sym2 V := fun k =>
    match k.1 with | 0 => r₀ | 1 => r₁ | 2 => b₀ | _ => b₁
  have hfin4_cases : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  have hc_in_cut : ∀ k : Fin 4, cFun k ∈ cutEdges G X := by
    intro k
    have hsubR : ({r₀, r₁} : Finset (Sym2 V)) ⊆ cutEdges G X := hr_eq ▸ inter_subset_right
    have hsubB : ({b₀, b₁} : Finset (Sym2 V)) ⊆ cutEdges G X := hb_eq ▸ inter_subset_right
    rcases hfin4_cases k with rfl | rfl | rfl | rfl
    · exact hsubR (by simp [cFun])
    · exact hsubR (by simp [cFun])
    · exact hsubB (by simp [cFun])
    · exact hsubB (by simp [cFun])
  have hrb_ne : ∀ r ∈ ({r₀, r₁} : Finset (Sym2 V)), ∀ b ∈ ({b₀, b₁} : Finset (Sym2 V)), r ≠ b := by
    intro r hr b hb hEq
    subst hEq
    exact Finset.disjoint_left.mp hdisj
      (mem_inter.mp (hr_eq.symm ▸ hr)).1 (mem_inter.mp (hb_eq.symm ▸ hb)).1
  have hc_inj_raw : Function.Injective cFun := by
    intro a b hEq
    rcases hfin4_cases a with rfl | rfl | rfl | rfl <;>
      rcases hfin4_cases b with rfl | rfl | rfl | rfl
    all_goals try rfl
    · exact absurd hEq hr_ne
    · exact absurd hEq (hrb_ne r₀ (by simp) b₀ (by simp))
    · exact absurd hEq (hrb_ne r₀ (by simp) b₁ (by simp))
    · exact absurd hEq hr_ne.symm
    · exact absurd hEq (hrb_ne r₁ (by simp) b₀ (by simp))
    · exact absurd hEq (hrb_ne r₁ (by simp) b₁ (by simp))
    · exact absurd hEq.symm (hrb_ne r₀ (by simp) b₀ (by simp))
    · exact absurd hEq.symm (hrb_ne r₁ (by simp) b₀ (by simp))
    · exact absurd hEq hb_ne
    · exact absurd hEq.symm (hrb_ne r₀ (by simp) b₁ (by simp))
    · exact absurd hEq.symm (hrb_ne r₁ (by simp) b₁ (by simp))
    · exact absurd hEq hb_ne.symm
  have hends : ∀ k : Fin 4, ∃ (x : {v : V // v ∈ X}) (y : {v : V // v ∈ Xᶜ}), cFun k = s(x.1, y.1) := by
    intro k
    have heK := hc_in_cut k
    rcases (mem_filter.mp heK).2 with ⟨⟨x, hxX, hxe⟩, ⟨y, hyY, hye⟩⟩
    have heG : cFun k ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (mem_filter.mp heK).1
    have hend := (Multigraph.ofSimpleGraph G).ends_eq_mk_other ⟨cFun k, heG⟩ x hxe
    change cFun k = s(x, _) at hend
    have hxy : x ≠ y := fun h => (mem_compl.mp hyY) (h ▸ hxX)
    have ho : (Multigraph.ofSimpleGraph G).other ⟨cFun k, heG⟩ x hxe = y := by
      rw [hend, Sym2.mem_iff] at hye; exact (hye.resolve_left hxy.symm).symm
    exact ⟨⟨x, hxX⟩, ⟨y, hyY⟩, by rw [hend, ho]⟩
  let pX : Fin 4 → {v : V // v ∈ X} := fun k => Classical.choose (hends k)
  let pY : Fin 4 → {v : V // v ∈ Xᶜ} := fun k => Classical.choose (Classical.choose_spec (hends k))
  have hp_eq : ∀ k : Fin 4, cFun k = s((pX k).1, (pY k).1) := fun k =>
    Classical.choose_spec (Classical.choose_spec (hends k))
  have hc_edge : ∀ k : Fin 4, s((pX k).1, (pY k).1) ∈ G.edgeSet := fun k => by
    rw [← hp_eq k]; exact SimpleGraph.mem_edgeFinset.mp (mem_filter.mp (hc_in_cut k)).1
  have hc_inj : Function.Injective (fun k : Fin 4 => s((pX k).1, (pY k).1)) := by
    intro a b h; exact hc_inj_raw ((hp_eq a).trans (h.trans (hp_eq b).symm))
  have hcut_img : cutEdges G X = univ.image fun k : Fin 4 => s((pX k).1, (pY k).1) := by
    have hunion_cut : (R ∩ cutEdges G X) ∪ (B ∩ cutEdges G X) = cutEdges G X := by
      rw [← union_inter_distrib_right, hunion,
        Finset.inter_eq_right.mpr (show cutEdges G X ⊆ G.edgeFinset from fun e he => (mem_filter.mp he).1)]
    rw [← hunion_cut, hr_eq, hb_eq]
    ext e
    simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and]
    constructor
    · rintro ((rfl | rfl) | (rfl | rfl))
      · exact ⟨0, (hp_eq 0).symm⟩
      · exact ⟨1, (hp_eq 1).symm⟩
      · exact ⟨2, (hp_eq 2).symm⟩
      · exact ⟨3, (hp_eq 3).symm⟩
    · rintro ⟨k, rfl⟩
      rw [← hp_eq k]
      rcases hfin4_cases k with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hR_cut : R ∩ cutEdges G X = {s((pX 0).1, (pY 0).1), s((pX 1).1, (pY 1).1)} := by
    rw [hr_eq, ← hp_eq 0, ← hp_eq 1]; rfl
  have hB_cut : B ∩ cutEdges G X = {s((pX 2).1, (pY 2).1), s((pX 3).1, (pY 3).1)} := by
    rw [hb_eq, ← hp_eq 2, ← hp_eq 3]; rfl
  have hR_img : R ∩ cutEdges G X =
      univ.image fun k : Fin 2 => s(((pX ∘ pairEmb matchI 0) k).1, ((pY ∘ pairEmb matchI 0) k).1) := by
    rw [hR_cut]
    ext e; simp only [mem_insert, mem_singleton, mem_image, mem_univ, true_and]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨⟨k, hk⟩, rfl⟩
      match k, hk with | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inr rfl
  have hB_img : B ∩ cutEdges G X =
      univ.image fun k : Fin 2 => s(((pX ∘ pairEmb matchI 2) k).1, ((pY ∘ pairEmb matchI 2) k).1) := by
    rw [hB_cut]
    ext e; simp only [mem_insert, mem_singleton, mem_image, mem_univ, true_and]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨⟨k, hk⟩, rfl⟩
      match k, hk with | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inr rfl
  have hR_covs :
      (sideMultigraph G X (internalEdges G X) (Subset.refl _) vX).IsPathCover (m := 1)
        (pX ∘ pairEmb matchI 0) matchFin2 (univ.filter fun e => e.1 ∈ R) ∧
      (sideMultigraph G Xᶜ (internalEdges G Xᶜ) (Subset.refl _) vY).IsPathCover (m := 1)
        (pY ∘ pairEmb matchI 0) matchFin2 (univ.filter fun e => e.1 ∈ R) := by
    obtain ⟨μRX, μRY, hRX_cov, hRY_cov, _⟩ :=
      restrict_isHamiltonCycleEdges (r := 1) (by omega) G X (internalEdges G X) (internalEdges G Xᶜ)
        (Subset.refl _) (Subset.refl _) vX vY (pX ∘ pairEmb matchI 0) (pY ∘ pairEmb matchI 0)
        (fun a b h => (pairEmb matchI 0).injective (hc_inj h)) hR hR_img
        inter_subset_right inter_subset_right
    rw [perfMatch2_eq_matchFin2 μRX] at hRX_cov
    rw [perfMatch2_eq_matchFin2 μRY] at hRY_cov
    exact ⟨hRX_cov, hRY_cov⟩
  have hB_covs :
      (sideMultigraph G X (internalEdges G X) (Subset.refl _) vX).IsPathCover (m := 1)
        (pX ∘ pairEmb matchI 2) matchFin2 (univ.filter fun e => e.1 ∈ B) ∧
      (sideMultigraph G Xᶜ (internalEdges G Xᶜ) (Subset.refl _) vY).IsPathCover (m := 1)
        (pY ∘ pairEmb matchI 2) matchFin2 (univ.filter fun e => e.1 ∈ B) := by
    obtain ⟨μBX, μBY, hBX_cov, hBY_cov, _⟩ :=
      restrict_isHamiltonCycleEdges (r := 1) (by omega) G X (internalEdges G X) (internalEdges G Xᶜ)
        (Subset.refl _) (Subset.refl _) vX vY (pX ∘ pairEmb matchI 2) (pY ∘ pairEmb matchI 2)
        (fun a b h => (pairEmb matchI 2).injective (hc_inj h)) hB hB_img
        inter_subset_right inter_subset_right
    rw [perfMatch2_eq_matchFin2 μBX] at hBX_cov
    rw [perfMatch2_eq_matchFin2 μBY] at hBY_cov
    exact ⟨hBX_cov, hBY_cov⟩
  have hRX_cov := hR_covs.1
  have hRY_cov := hR_covs.2
  have hBX_cov := hB_covs.1
  have hBY_cov := hB_covs.2
  -- Prove `matchI` is loop-free on `pX` and `pY` (any coincident endpoints of a spanning 1-path
  -- on `≥ 2` vertices would isolate that vertex!).
  have hcardX4 : 4 ≤ Fintype.card {v : V // v ∈ X} := by rw [Fintype.card_coe]; exact hX4
  have hcardY4 : 4 ≤ Fintype.card {v : V // v ∈ Xᶜ} := by rw [Fintype.card_coe]; exact hXc4
  have hpX01 : pX 0 ≠ pX 1 := endpoints_ne_of_onePathCover (by omega) hRX_cov
  have hpX23 : pX 2 ≠ pX 3 := endpoints_ne_of_onePathCover (by omega) hBX_cov
  have hpY01 : pY 0 ≠ pY 1 := endpoints_ne_of_onePathCover (by omega) hRY_cov
  have hpY23 : pY 2 ≠ pY 3 := endpoints_ne_of_onePathCover (by omega) hBY_cov
  have hlf_X : Multigraph.IsLoopFree pX matchI := fun ⟨k, hk⟩ => by
    match k, hk with
    | 0, _ => exact hpX01 | 1, _ => exact hpX01.symm
    | 2, _ => exact hpX23 | 3, _ => exact hpX23.symm
  have hlf_Y : Multigraph.IsLoopFree pY matchI := fun ⟨k, hk⟩ => by
    match k, hk with
    | 0, _ => exact hpY01 | 1, _ => exact hpY01.symm
    | 2, _ => exact hpY23 | 3, _ => exact hpY23.symm
  have hGX_deg : ∀ x : {v : V // v ∈ X},
      (sideMultigraph G X (internalEdges G X) (Subset.refl _) vX).deg univ x +
        Multigraph.portMult pX x = 4 := by
    intro x
    rw [sideMultigraph_deg]
    have hmap : (univ : Finset {e : Sym2 V // e ∈ internalEdges G X}).map
        ⟨Subtype.val, Subtype.val_injective⟩ = internalEdges G X := by ext e; simp
    have hpm : Multigraph.portMult pX x = edgeSetDeg (cutEdges G X) x.1 := by
      rw [hcut_img]; unfold Multigraph.portMult edgeSetDeg
      refine Finset.card_bij (fun k _ => s((pX k).1, (pY k).1)) ?_ (fun _ _ _ _ h => hc_inj h) ?_
      · intro k hk
        exact mem_filter.mpr ⟨mem_image_of_mem (fun k => s((pX k).1, (pY k).1)) (mem_univ k),
          by rw [(mem_filter.mp hk).2]; simp⟩
      · intro e he
        rcases mem_filter.mp he with ⟨hm, hxe⟩
        rcases mem_image.mp hm with ⟨k, _, rfl⟩
        rw [Sym2.mem_iff] at hxe
        rcases hxe with h1 | h2
        · exact ⟨k, mem_filter.mpr ⟨mem_univ _, Subtype.ext h1.symm⟩, rfl⟩
        · exact absurd (h2 ▸ x.2) (mem_compl.mp (pY k).2)
    rw [hmap, hpm]; exact hdegX4 x.1 x.2
  have hGY_deg : ∀ y : {v : V // v ∈ Xᶜ},
      (sideMultigraph G Xᶜ (internalEdges G Xᶜ) (Subset.refl _) vY).deg univ y +
        Multigraph.portMult pY y = 4 := by
    intro y
    rw [sideMultigraph_deg]
    have hmap : (univ : Finset {e : Sym2 V // e ∈ internalEdges G Xᶜ}).map
        ⟨Subtype.val, Subtype.val_injective⟩ = internalEdges G Xᶜ := by ext e; simp
    have hpm : Multigraph.portMult pY y = edgeSetDeg (cutEdges G X) y.1 := by
      rw [hcut_img]; unfold Multigraph.portMult edgeSetDeg
      refine Finset.card_bij (fun k _ => s((pX k).1, (pY k).1)) ?_ (fun _ _ _ _ h => hc_inj h) ?_
      · intro k hk
        exact mem_filter.mpr ⟨mem_image_of_mem (fun k => s((pX k).1, (pY k).1)) (mem_univ k),
          by rw [(mem_filter.mp hk).2]; simp⟩
      · intro e he
        rcases mem_filter.mp he with ⟨hm, hye⟩
        rcases mem_image.mp hm with ⟨k, _, rfl⟩
        rw [Sym2.mem_iff] at hye
        rcases hye with h1 | h2
        · exact absurd (h1 ▸ (pX k).2) (mem_compl.mp y.2)
        · exact ⟨k, mem_filter.mpr ⟨mem_univ _, Subtype.ext h2.symm⟩, rfl⟩
    rw [hmap, hpm]; exact hdegY4 y.1 y.2
  have hRX_compl : (univ.filter fun e : {e : Sym2 V // e ∈ internalEdges G X} => e.1 ∈ R)ᶜ =
      univ.filter fun e => e.1 ∈ B := by
    ext e; simp only [mem_compl, mem_filter, mem_univ, true_and]
    constructor
    · intro hnotR
      have hu : e.1 ∈ R ∪ B := by rw [hunion]; exact (mem_filter.mp e.2).1
      exact (mem_union.mp hu).resolve_left hnotR
    · intro hBe hRe; exact Finset.disjoint_left.mp hdisj hRe hBe
  have hRY_compl : (univ.filter fun e : {e : Sym2 V // e ∈ internalEdges G Xᶜ} => e.1 ∈ R)ᶜ =
      univ.filter fun e => e.1 ∈ B := by
    ext e; simp only [mem_compl, mem_filter, mem_univ, true_and]
    constructor
    · intro hnotR
      have hu : e.1 ∈ R ∪ B := by rw [hunion]; exact (mem_filter.mp e.2).1
      exact (mem_union.mp hu).resolve_left hnotR
    · intro hBe hRe; exact Finset.disjoint_left.mp hdisj hRe hBe
  exact ⟨⟨vX, vY, pX, pY, hc_edge, hc_inj, hcut_img, hR_cut, hB_cut, hcardX4, hcardY4,
      hGX_deg, hGY_deg, hRX_cov, hRY_cov, hBX_cov, hBY_cov, hRX_compl, hRY_compl, hlf_X, hlf_Y⟩,
    fun e0 he0 => (hp_eq 0).symm.trans (hr0_spec e0 he0)⟩

/-- Helper: substituting an alternate spanning `0-1` path `S_X ≠ R_X` on `X` produces a second
Hamilton cycle `H ≠ R` containing ALL of `R ∩ internalEdges G Xᶜ` and BOTH red cut edges
`R ∩ cutEdges G X`, plus every edge in `S_X`. -/
lemma splice_alt_X_path (G : SimpleGraph V) {R B : Finset (Sym2 V)} {X : Finset V}
    (s : FourCutSetup G R B X)
    {SX : Finset {e : Sym2 V // e ∈ internalEdges G X}}
    (hSX : (sideMultigraph G X (internalEdges G X) (Subset.refl _) s.vX).IsPathCover (m := 1)
      (s.pX ∘ pairEmb matchI 0) matchFin2 SX)
    (hne : SX ≠ univ.filter fun e => e.1 ∈ R) :
    let SY : Finset {e : Sym2 V // e ∈ internalEdges G Xᶜ} := univ.filter fun e => e.1 ∈ R
    let H := SX.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
      SY.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ (R ∩ cutEdges G X)
    IsHamiltonCycleEdges G H ∧ H ≠ R ∧
      (R ∩ internalEdges G Xᶜ ⊆ H) ∧ (R ∩ cutEdges G X ⊆ H) ∧
      (SX.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ H) := by
  intro SY H
  have himg : (univ.image fun k : Fin 2 =>
      s(((s.pX ∘ pairEmb matchI 0) k).1, ((s.pY ∘ pairEmb matchI 0) k).1)) = R ∩ cutEdges G X := by
    rw [s.hR_cut]
    ext e; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨k, hk⟩, rfl⟩
      match k, hk with | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  obtain ⟨hHam, _⟩ := splice_pathCovers (r := 1) (by omega) G X (internalEdges G X) (internalEdges G Xᶜ)
    (Subset.refl _) (Subset.refl _) s.vX s.vY (s.pX ∘ pairEmb matchI 0) (s.pY ∘ pairEmb matchI 0)
    (fun k => s.hc_edge (pairEmb matchI 0 k))
    (fun a b h => (pairEmb matchI 0).injective (s.hc_inj h))
    hSX s.hRY_cov (PerfMatch.matchConnected_fin2 matchFin2 matchFin2)
  rw [himg] at hHam
  have hH_ne_R : H ≠ R := by
    intro hEq
    apply hne
    ext e
    have hm := Finset.ext_iff.mp hEq e.1
    have heNotY : e.1 ∉ SY.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      intro hmy
      rcases mem_map.mp hmy with ⟨y, _, hy⟩
      change y.1 = e.1 at hy
      have heG : e.1 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (mem_filter.mp e.2).1
      rcases (Multigraph.ofSimpleGraph G).exists_ends_pair ⟨e.1, heG⟩ with ⟨a, _, _, hend⟩
      change e.1 = s(a, _) at hend
      have haX := (mem_filter.mp e.2).2 a (by simp [hend])
      have haY := (mem_filter.mp y.2).2 a (by rw [hy]; simp [hend])
      exact (mem_compl.mp haY) haX
    have heNotCut : e.1 ∉ R ∩ cutEdges G X := by
      intro hmk
      rcases (mem_filter.mp (mem_inter.mp hmk).2).2.2 with ⟨y, hyY, hye⟩
      exact (mem_compl.mp hyY) ((mem_filter.mp e.2).2 y hye)
    simp only [H, mem_union, heNotY, heNotCut, or_false, mem_map, Function.Embedding.coeFn_mk] at hm
    simp only [mem_filter, mem_univ, true_and]
    rw [← hm]
    exact ⟨fun heS => ⟨e, heS, rfl⟩, fun ⟨x, hxS, hxe⟩ => (Subtype.ext hxe : x = e) ▸ hxS⟩
  have hY_sub : R ∩ internalEdges G Xᶜ ⊆ H := by
    intro e he
    rcases mem_inter.mp he with ⟨heR, heI⟩
    exact mem_union_left _ (mem_union_right _ (mem_map.mpr ⟨⟨e, heI⟩, mem_filter.mpr ⟨mem_univ _, heR⟩, rfl⟩))
  exact ⟨hHam, hH_ne_R, hY_sub, subset_union_right, subset_union_left.trans subset_union_left⟩

/-- Symmetric helper: substituting an alternate spanning `0-1` path `S_Y ≠ R_Y` on `Xᶜ`. -/
lemma splice_alt_Y_path (G : SimpleGraph V) {R B : Finset (Sym2 V)} {X : Finset V}
    (s : FourCutSetup G R B X)
    {SY : Finset {e : Sym2 V // e ∈ internalEdges G Xᶜ}}
    (hSY : (sideMultigraph G Xᶜ (internalEdges G Xᶜ) (Subset.refl _) s.vY).IsPathCover (m := 1)
      (s.pY ∘ pairEmb matchI 0) matchFin2 SY)
    (hne : SY ≠ univ.filter fun e => e.1 ∈ R) :
    let SX : Finset {e : Sym2 V // e ∈ internalEdges G X} := univ.filter fun e => e.1 ∈ R
    let H := SX.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
      SY.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ (R ∩ cutEdges G X)
    IsHamiltonCycleEdges G H ∧ H ≠ R ∧
      (R ∩ internalEdges G X ⊆ H) ∧ (R ∩ cutEdges G X ⊆ H) ∧
      (SY.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ H) := by
  intro SX H
  have himg : (univ.image fun k : Fin 2 =>
      s(((s.pX ∘ pairEmb matchI 0) k).1, ((s.pY ∘ pairEmb matchI 0) k).1)) = R ∩ cutEdges G X := by
    rw [s.hR_cut]
    ext e; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨k, hk⟩, rfl⟩
      match k, hk with | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  obtain ⟨hHam, _⟩ := splice_pathCovers (r := 1) (by omega) G X (internalEdges G X) (internalEdges G Xᶜ)
    (Subset.refl _) (Subset.refl _) s.vX s.vY (s.pX ∘ pairEmb matchI 0) (s.pY ∘ pairEmb matchI 0)
    (fun k => s.hc_edge (pairEmb matchI 0 k))
    (fun a b h => (pairEmb matchI 0).injective (s.hc_inj h))
    s.hRX_cov hSY (PerfMatch.matchConnected_fin2 matchFin2 matchFin2)
  rw [himg] at hHam
  have hH_ne_R : H ≠ R := by
    intro hEq
    apply hne
    ext e
    have hm := Finset.ext_iff.mp hEq e.1
    have heNotX : e.1 ∉ SX.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      intro hmx
      rcases mem_map.mp hmx with ⟨x, _, hx⟩
      change x.1 = e.1 at hx
      have heG : e.1 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (mem_filter.mp e.2).1
      rcases (Multigraph.ofSimpleGraph G).exists_ends_pair ⟨e.1, heG⟩ with ⟨a, _, _, hend⟩
      change e.1 = s(a, _) at hend
      have haY := (mem_filter.mp e.2).2 a (by simp [hend])
      have haX := (mem_filter.mp x.2).2 a (by rw [hx]; simp [hend])
      exact (mem_compl.mp haY) haX
    have heNotCut : e.1 ∉ R ∩ cutEdges G X := by
      intro hmk
      rcases (mem_filter.mp (mem_inter.mp hmk).2).2.1 with ⟨x, hxX, hxe⟩
      exact (mem_compl.mp ((mem_filter.mp e.2).2 x hxe)) hxX
    simp only [H, mem_union, heNotX, heNotCut, false_or, or_false, mem_map,
      Function.Embedding.coeFn_mk] at hm
    simp only [mem_filter, mem_univ, true_and]
    rw [← hm]
    exact ⟨fun heS => ⟨e, heS, rfl⟩, fun ⟨x, hxS, hxe⟩ => (Subtype.ext hxe : x = e) ▸ hxS⟩
  have hX_sub : R ∩ internalEdges G X ⊆ H := by
    intro e he
    rcases mem_inter.mp he with ⟨heR, heI⟩
    exact mem_union_left _ (mem_union_left _ (mem_map.mpr ⟨⟨e, heI⟩, mem_filter.mpr ⟨mem_univ _, heR⟩, rfl⟩))
  exact ⟨hHam, hH_ne_R, hX_sub, subset_union_right, subset_union_right.trans subset_union_left⟩

/-- Helper: in completion `matchI` on a side `GZ`, the original `(R_Z ∪ {e_01}, B_Z ∪ {e_23})` is
an ordered Hamilton decomposition placing `e_01` and `e_23` in different cycles. -/
lemma orig_decomp_matchI {VZ EZ : Type*} [Fintype VZ] [DecidableEq VZ] [Fintype EZ] [DecidableEq EZ]
    (GZ : Multigraph VZ EZ) (pZ : Fin 4 → VZ) (hlf : Multigraph.IsLoopFree pZ matchI)
    (RZ BZ : Finset EZ) (hcompl : RZᶜ = BZ)
    (hRZ : GZ.IsPathCover (m := 1) (pZ ∘ pairEmb matchI 0) matchFin2 RZ)
    (hBZ : GZ.IsPathCover (m := 1) (pZ ∘ pairEmb matchI 2) matchFin2 BZ) :
    let G_I := GZ.completeSide (m := 2) pZ matchI hlf
    let e₀₁ : {e : Sym2 (Fin 4) // e ∈ matchI.pairs} := ⟨s(0, 1), mem_image_of_mem _ (mem_univ 0)⟩
    let e₂₃ : {e : Sym2 (Fin 4) // e ∈ matchI.pairs} := ⟨s(2, 3), mem_image_of_mem _ (mem_univ 2)⟩
    let C₁ := RZ.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr e₀₁}
    let C₂ := BZ.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr e₂₃}
    G_I.IsOrderedHamDecomp C₁ C₂ ∧ Sum.inr e₀₁ ∈ C₁ ∧ Sum.inr e₂₃ ∈ C₂ := by
  intro G_I e₀₁ e₂₃ C₁ C₂
  have hpairs : (univ : Finset {e : Sym2 (Fin 4) // e ∈ matchI.pairs}) = {e₀₁, e₂₃} := by
    ext ⟨e, he⟩
    simp only [mem_univ, mem_insert, mem_singleton, true_iff, Subtype.ext_iff, e₀₁, e₂₃]
    rcases mem_image.mp he with ⟨⟨k, hk⟩, _, rfl⟩
    match k, hk with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inl Sym2.eq_swap
    | 2, _ => exact Or.inr rfl
    | 3, _ => exact Or.inr Sym2.eq_swap
  have he_ne : e₀₁ ≠ e₂₃ := by intro h; have := congrArg Subtype.val h; exact nomatch (by decide : s((0 : Fin 4), 1) ≠ s(2, 3)) this
  have hC₁_ham : G_I.IsHamiltonCycle C₁ := by
    have hι : ∀ k : Fin 2, matchI.mate (pairEmb matchI 0 k) = pairEmb matchI 0 (matchFin2.mate k) := by
      intro ⟨k, hk⟩; match k, hk with | 0, _ => rfl | 1, _ => rfl
    have himg : ((univ : Finset (Fin 2)).image fun k =>
        (⟨s(pairEmb matchI 0 k, matchI.mate (pairEmb matchI 0 k)), mem_image_of_mem _ (mem_univ _)⟩ :
          {e : Sym2 (Fin 4) // e ∈ matchI.pairs})) = {e₀₁} := by
      ext ⟨e, he⟩; simp only [mem_image, mem_univ, true_and, mem_singleton, Subtype.ext_iff, e₀₁]
      constructor
      · rintro ⟨⟨k, hk⟩, hke⟩; rw [← hke]
        match k, hk with | 0, _ => rfl | 1, _ => exact Sym2.eq_swap
      · intro h; exact ⟨0, h.symm⟩
    have hEq : C₁ = RZ.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        ((univ : Finset (Fin 2)).image fun k =>
          ⟨s(pairEmb matchI 0 k, matchI.mate (pairEmb matchI 0 k)), mem_image_of_mem _ (mem_univ _)⟩).map
          ⟨Sum.inr, Sum.inr_injective⟩ := by
      rw [himg]; simp [C₁]
    rw [hEq]
    exact (GZ.completeSide_subset_isPathCover (m := 2) (r := 1) (by omega) pZ matchI hlf
      (pairEmb matchI 0) matchFin2 hι RZ).mpr ⟨matchFin2, hRZ, PerfMatch.matchConnected_fin2 _ _⟩
  have hC₂_ham : G_I.IsHamiltonCycle C₂ := by
    have hι : ∀ k : Fin 2, matchI.mate (pairEmb matchI 2 k) = pairEmb matchI 2 (matchFin2.mate k) := by
      intro ⟨k, hk⟩; match k, hk with | 0, _ => rfl | 1, _ => rfl
    have himg : ((univ : Finset (Fin 2)).image fun k =>
        (⟨s(pairEmb matchI 2 k, matchI.mate (pairEmb matchI 2 k)), mem_image_of_mem _ (mem_univ _)⟩ :
          {e : Sym2 (Fin 4) // e ∈ matchI.pairs})) = {e₂₃} := by
      ext ⟨e, he⟩; simp only [mem_image, mem_univ, true_and, mem_singleton, Subtype.ext_iff, e₂₃]
      constructor
      · rintro ⟨⟨k, hk⟩, hke⟩; rw [← hke]
        match k, hk with | 0, _ => rfl | 1, _ => exact Sym2.eq_swap
      · intro h; exact ⟨0, h.symm⟩
    have hEq : C₂ = BZ.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        ((univ : Finset (Fin 2)).image fun k =>
          ⟨s(pairEmb matchI 2 k, matchI.mate (pairEmb matchI 2 k)), mem_image_of_mem _ (mem_univ _)⟩).map
          ⟨Sum.inr, Sum.inr_injective⟩ := by
      rw [himg]; simp [C₂]
    rw [hEq]
    exact (GZ.completeSide_subset_isPathCover (m := 2) (r := 1) (by omega) pZ matchI hlf
      (pairEmb matchI 2) matchFin2 hι BZ).mpr ⟨matchFin2, hBZ, PerfMatch.matchConnected_fin2 _ _⟩
  have hdisj : Disjoint C₁ C₂ := by
    rw [Finset.disjoint_left]
    intro g h1 h2
    rcases mem_union.mp h1 with h1l | h1r <;> rcases mem_union.mp h2 with h2l | h2r
    · rcases mem_map.mp h1l with ⟨e1, he1, rfl⟩
      rcases mem_map.mp h2l with ⟨e2, he2, hEq⟩
      have : e2 = e1 := Sum.inl.inj (show Sum.inl e2 = Sum.inl e1 from hEq)
      rw [← hcompl, mem_compl] at he2
      exact he2 (this ▸ he1)
    · rcases mem_map.mp h1l with ⟨e1, _, rfl⟩
      have h := mem_singleton.mp h2r; change Sum.inl e1 = Sum.inr e₂₃ at h; exact nomatch h
    · rcases mem_map.mp h2l with ⟨e2, _, rfl⟩
      have h := mem_singleton.mp h1r; change Sum.inl e2 = Sum.inr e₀₁ at h; exact nomatch h
    · exact he_ne (Sum.inr.inj ((mem_singleton.mp h1r).symm.trans (mem_singleton.mp h2r)))
  have hunion : C₁ ∪ C₂ = univ := by
    ext g
    simp only [C₁, C₂, mem_union, mem_map, mem_singleton, mem_univ, iff_true, Function.Embedding.coeFn_mk]
    rcases g with e | a
    · by_cases he : e ∈ RZ
      · exact Or.inl (Or.inl ⟨e, he, rfl⟩)
      · exact Or.inr (Or.inl ⟨e, hcompl ▸ mem_compl.mpr he, rfl⟩)
    · have ha : a = e₀₁ ∨ a = e₂₃ := by
        have : a ∈ ({e₀₁, e₂₃} : Finset _) := by rw [← hpairs]; exact mem_univ a
        simpa using this
      rcases ha with rfl | rfl
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inr rfl)
  exact ⟨⟨hdisj, hunion, hC₁_ham, hC₂_ham⟩, mem_union_right _ (mem_singleton_self _),
    mem_union_right _ (mem_singleton_self _)⟩

/-! ### Theorem 1: Mark-free side companion -/

/-- **Mark-Free Side Switching Theorem** (unconditional on `SimpleGraph V`, coincident ports allowed):
If `G = R ∪ B` is a 4-regular simple graph with a 4-cut `(X, Xᶜ)` (`2 ≤ |X|`, `2 ≤ |Xᶜ|`), then
there exists a second Hamilton cycle `H ≠ R` containing ALL red edges internal to `Xᶜ` and BOTH
red cut edges (preserving arbitrarily many marks outside `X` or on the cut). -/
theorem fourCut_markFreeSide_second_hamilton (G : SimpleGraph V) (hreg : IsFourRegularSimple G)
    (R B : Finset (Sym2 V)) (X : Finset V)
    (hR : IsHamiltonCycleEdges G R) (hB : IsHamiltonCycleEdges G B)
    (hdisj : Disjoint R B) (hX2 : 2 ≤ X.card) (hXc2 : 2 ≤ Xᶜ.card)
    (hcut4 : (cutEdges G X).card = 4) :
    ∃ H : Finset (Sym2 V), IsHamiltonCycleEdges G H ∧ H ≠ R ∧
      (R ∩ internalEdges G Xᶜ ⊆ H) ∧ (R ∩ cutEdges G X ⊆ H) := by
  obtain ⟨s, _⟩ := mkFourCutSetup G hreg hR hB hdisj hX2 hXc2 hcut4 none
  let GX := sideMultigraph G X (internalEdges G X) (Subset.refl _) s.vX
  let G_I := GX.completeSide (m := 2) s.pX matchI s.hlf_X
  have hreg_I : G_I.IsFourRegular := GX.completeSide_isFourRegular (m := 2) s.pX matchI s.hlf_X s.hGX_deg
  let RX : Finset {e : Sym2 V // e ∈ internalEdges G X} := univ.filter fun e => e.1 ∈ R
  let BX : Finset {e : Sym2 V // e ∈ internalEdges G X} := univ.filter fun e => e.1 ∈ B
  obtain ⟨hD0, h01_in, h23_in⟩ :=
    orig_decomp_matchI GX s.pX s.hlf_X RX BX s.hRX_compl s.hRX_cov s.hBX_cov
  let e₀₁ : {e : Sym2 (Fin 4) // e ∈ matchI.pairs} := ⟨s(0, 1), mem_image_of_mem _ (mem_univ 0)⟩
  let e₂₃ : {e : Sym2 (Fin 4) // e ∈ matchI.pairs} := ⟨s(2, 3), mem_image_of_mem _ (mem_univ 2)⟩
  have hne : (Sum.inr e₀₁ : Sum {e : Sym2 V // e ∈ internalEdges G X} {e : Sym2 (Fin 4) // e ∈ matchI.pairs}) ≠
      Sum.inr e₂₃ := fun h => by
    have := congrArg Subtype.val (Sum.inr.inj h)
    exact nomatch (by decide : s((0 : Fin 4), 1) ≠ s(2, 3)) this
  -- Apply Thomason Corollary 5.1 (`exists_second_hamDecomp_diff`) to `G_I`!
  obtain ⟨D₁, D₂, hD', h01_D₁, h23_D₂, hD'_ne⟩ :=
    G_I.exists_second_hamDecomp_diff hreg_I hne hD0 h01_in h23_in
  let SX : Finset {e : Sym2 V // e ∈ internalEdges G X} := univ.filter fun e => Sum.inl e ∈ D₁
  have hpairs : (univ : Finset {e : Sym2 (Fin 4) // e ∈ matchI.pairs}) = {e₀₁, e₂₃} := by
    ext ⟨e, he⟩
    simp only [mem_univ, mem_insert, mem_singleton, true_iff, Subtype.ext_iff, e₀₁, e₂₃]
    rcases mem_image.mp he with ⟨⟨k, hk⟩, _, rfl⟩
    match k, hk with
    | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inl Sym2.eq_swap
    | 2, _ => exact Or.inr rfl | 3, _ => exact Or.inr Sym2.eq_swap
  have hD₁_eq : D₁ = SX.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      ((univ : Finset (Fin 2)).image fun k =>
        ⟨s(pairEmb matchI 0 k, matchI.mate (pairEmb matchI 0 k)), mem_image_of_mem _ (mem_univ _)⟩).map
        ⟨Sum.inr, Sum.inr_injective⟩ := by
    have himg : ((univ : Finset (Fin 2)).image fun k =>
        (⟨s(pairEmb matchI 0 k, matchI.mate (pairEmb matchI 0 k)), mem_image_of_mem _ (mem_univ _)⟩ :
          {e : Sym2 (Fin 4) // e ∈ matchI.pairs})) = {e₀₁} := by
      ext ⟨e, he⟩; simp only [mem_image, mem_univ, true_and, mem_singleton, Subtype.ext_iff, e₀₁]
      constructor
      · rintro ⟨⟨k, hk⟩, hke⟩; rw [← hke]
        match k, hk with | 0, _ => rfl | 1, _ => exact Sym2.eq_swap
      · intro h; exact ⟨0, h.symm⟩
    rw [himg]
    ext g
    rcases g with e | a
    · simp [SX]
    · simp only [mem_union, mem_map, Function.Embedding.coeFn_mk, mem_singleton, reduceCtorEq,
        and_false, exists_false, false_or, exists_eq_left, Sum.inr.injEq]
      have ha : a = e₀₁ ∨ a = e₂₃ := by
        have : a ∈ ({e₀₁, e₂₃} : Finset _) := by rw [← hpairs]; exact mem_univ a
        simpa using this
      rcases ha with rfl | rfl
      · simp [h01_D₁]
      · exact iff_of_false (fun hm => Finset.disjoint_left.mp hD'.1 hm h23_D₂)
          (fun h => hne (congrArg Sum.inr h))
  have hSX_ne : SX ≠ RX := by
    intro hSXeq
    apply hD'_ne
    have hD1_eq0 : D₁ = RX.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr e₀₁} := by
      rw [hD₁_eq, hSXeq]
      have himg : ((univ : Finset (Fin 2)).image fun k =>
          (⟨s(pairEmb matchI 0 k, matchI.mate (pairEmb matchI 0 k)), mem_image_of_mem _ (mem_univ _)⟩ :
            {e : Sym2 (Fin 4) // e ∈ matchI.pairs})) = {e₀₁} := by
        ext ⟨e, he⟩; simp only [mem_image, mem_univ, true_and, mem_singleton, Subtype.ext_iff, e₀₁]
        constructor
        · rintro ⟨⟨k, hk⟩, hke⟩; rw [← hke]
          match k, hk with | 0, _ => rfl | 1, _ => exact Sym2.eq_swap
        · intro h; exact ⟨0, h.symm⟩
      rw [himg]; simp
    have hD2_eq0 : D₂ = BX.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr e₂₃} := by
      ext g
      have h1 : g ∈ D₂ ↔ g ∉ D₁ :=
        ⟨fun hm h => Finset.disjoint_left.mp hD'.1 h hm,
         fun hn => (mem_union.mp (hD'.2.1.symm ▸ mem_univ g)).resolve_left hn⟩
      have h2 : g ∈ BX.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr e₂₃} ↔
          g ∉ RX.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr e₀₁} :=
        ⟨fun hm h => Finset.disjoint_left.mp hD0.1 h hm,
         fun hn => (mem_union.mp (hD0.2.1.symm ▸ mem_univ g)).resolve_left hn⟩
      rw [h1, h2, hD1_eq0]
    rw [hD1_eq0, hD2_eq0]
  have hι : ∀ k : Fin 2, matchI.mate (pairEmb matchI 0 k) = pairEmb matchI 0 (matchFin2.mate k) := by
    intro ⟨k, hk⟩; match k, hk with | 0, _ => rfl | 1, _ => rfl
  obtain ⟨μ', hSX_cov, _⟩ :=
    (GX.completeSide_subset_isPathCover (m := 2) (r := 1) (by omega) s.pX matchI s.hlf_X
      (pairEmb matchI 0) matchFin2 hι SX).mp (hD₁_eq ▸ hD'.2.2.1)
  rw [perfMatch2_eq_matchFin2 μ'] at hSX_cov
  obtain ⟨hHam, hHne, hYsub, hCsub, _⟩ := splice_alt_X_path G s hSX_cov hSX_ne
  exact ⟨_, hHam, hHne, hYsub, hCsub⟩

/-! ### Shared helper for 4-cut splicing of two cross covers or a switched pair -/

lemma splice_two_covers_fourCut (G : SimpleGraph V) {R B : Finset (Sym2 V)} {X : Finset V}
    (s : FourCutSetup G R B X) (hR : IsHamiltonCycleEdges G R) (hB : IsHamiltonCycleEdges G B)
    (hdisj : Disjoint R B) (hX2 : 2 ≤ X.card) (hXc2 : 2 ≤ Xᶜ.card)
    (hcut4 : (cutEdges G X).card = 4) (hreg : IsFourRegularSimple G)
    {μX μY : PerfMatch 4} (hne_m : μX ≠ μY)
    {SX : Finset {e : Sym2 V // e ∈ internalEdges G X}}
    {SY : Finset {e : Sym2 V // e ∈ internalEdges G Xᶜ}}
    (hSX : (sideMultigraph G X (internalEdges G X) (Subset.refl _) s.vX).IsPathCover (m := 2) s.pX μX SX)
    (hSY : (sideMultigraph G Xᶜ (internalEdges G Xᶜ) (Subset.refl _) s.vY).IsPathCover (m := 2) s.pY μY SY) :
    let H := SX.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
      SY.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ cutEdges G X
    IsHamiltonCycleEdges G H ∧ H ≠ R ∧
      (SX.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ H) ∧
      (SY.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ H) ∧
      (cutEdges G X ⊆ H) := by
  intro H
  obtain ⟨hHam, hCutH⟩ := splice_pathCovers (r := 2) (by omega) G X (internalEdges G X) (internalEdges G Xᶜ)
    (Subset.refl _) (Subset.refl _) s.vX s.vY s.pX s.pY s.hc_edge s.hc_inj
    hSX hSY ((PerfMatch.matchConnected_fin4_iff μX μY).mpr hne_m)
  rw [← s.hcut_img] at hHam hCutH
  have hH_ne : H ≠ R := by
    intro hEq
    subst hEq
    obtain ⟨_, _, _, hR2, _, _, _⟩ := fourCut_decomp_edges G hreg hR hB hdisj hX2 hXc2 hcut4
    rw [hCutH, hcut4] at hR2
    omega
  exact ⟨hHam, hH_ne, subset_union_left.trans subset_union_left,
    subset_union_right.trans subset_union_left, subset_union_right⟩

lemma splice_switched_pair_fourCut (G : SimpleGraph V) {R B : Finset (Sym2 V)} {X : Finset V}
    (s : FourCutSetup G R B X) (hdisj : Disjoint R B)
    (t : PerfMatch 4) (i : Fin 4) (hnot_ab : s(i, t.mate i) ≠ s(0, 1))
    {SX : Finset {e : Sym2 V // e ∈ internalEdges G X}}
    {SY : Finset {e : Sym2 V // e ∈ internalEdges G Xᶜ}}
    (hSX : (sideMultigraph G X (internalEdges G X) (Subset.refl _) s.vX).IsPathCover (m := 1)
      (s.pX ∘ pairEmb t i) matchFin2 SX)
    (hSY : (sideMultigraph G Xᶜ (internalEdges G Xᶜ) (Subset.refl _) s.vY).IsPathCover (m := 1)
      (s.pY ∘ pairEmb t i) matchFin2 SY) :
    let cutPair : Finset (Sym2 V) :=
      univ.image fun k : Fin 2 => s(((s.pX ∘ pairEmb t i) k).1, ((s.pY ∘ pairEmb t i) k).1)
    let H := SX.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
      SY.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ cutPair
    IsHamiltonCycleEdges G H ∧ H ≠ R ∧
      (SX.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ H) ∧
      (SY.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ H) ∧
      s((s.pX i).1, (s.pY i).1) ∈ H := by
  intro cutPair H
  obtain ⟨hHam, hCutH⟩ := splice_pathCovers (r := 1) (by omega) G X (internalEdges G X) (internalEdges G Xᶜ)
    (Subset.refl _) (Subset.refl _) s.vX s.vY (s.pX ∘ pairEmb t i) (s.pY ∘ pairEmb t i)
    (fun k => s.hc_edge (pairEmb t i k))
    (fun a b h => (pairEmb t i).injective (s.hc_inj h))
    hSX hSY (PerfMatch.matchConnected_fin2 matchFin2 matchFin2)
  have hH_ne : H ≠ R := by
    intro hEq
    -- Since `s(i, t.mate i) ≠ s(0, 1)`, one of `i` or `t.mate i` lies in `{2, 3}` (blue cut edge!).
    have hblue_idx : ∃ k : Fin 2, pairEmb t i k = 2 ∨ pairEmb t i k = 3 := by
      have hne_self : i ≠ t.mate i := (t.ne_self i).symm
      by_contra hall; push Not at hall
      have h0 := hall 0; have h1 := hall 1
      simp only [pairEmb] at h0 h1
      have hfin4 : ∀ x : Fin 4, x ≠ 2 → x ≠ 3 → x = 0 ∨ x = 1 := by decide
      rcases hfin4 i h0.1 h0.2 with hi0 | hi1 <;> rcases hfin4 (t.mate i) h1.1 h1.2 with hm0 | hm1
      · exact hne_self (hi0.trans hm0.symm)
      · exact hnot_ab (by rw [hm1, hi0])
      · exact hnot_ab (by rw [hm0, hi1, Sym2.eq_swap])
      · exact hne_self (hi1.trans hm1.symm)
    obtain ⟨k, hk⟩ := hblue_idx
    have he_in_H : s((s.pX (pairEmb t i k)).1, (s.pY (pairEmb t i k)).1) ∈ H :=
      mem_union_right _ (mem_image_of_mem _ (mem_univ k))
    have he_in_R : s((s.pX (pairEmb t i k)).1, (s.pY (pairEmb t i k)).1) ∈ R := by
      rwa [hEq] at he_in_H
    have he_in_B : s((s.pX (pairEmb t i k)).1, (s.pY (pairEmb t i k)).1) ∈ B := by
      have hm : s((s.pX (pairEmb t i k)).1, (s.pY (pairEmb t i k)).1) ∈ B ∩ cutEdges G X := by
        rw [s.hB_cut]
        rcases hk with h2 | h3
        · rw [h2]; simp
        · rw [h3]; simp
      exact (mem_inter.mp hm).1
    exact Finset.disjoint_left.mp hdisj he_in_R he_in_B
  exact ⟨hHam, hH_ne, subset_union_left.trans subset_union_left,
    subset_union_right.trans subset_union_left,
    mem_union_right _ (mem_image_of_mem (fun k : Fin 2 =>
      s(((s.pX ∘ pairEmb t i) k).1, ((s.pY ∘ pairEmb t i) k).1)) (mem_univ 0))⟩

/-- Helper: if a side has a unique `Q`-marked spanning `0-1` path (`R_Z`), then the split
decomposition count in `matchI` with `Q` on `e_01`'s cycle is `1` (odd!). -/
lemma unique_01_path_implies_P1_matchI {VZ EZ : Type*} [Fintype VZ] [DecidableEq VZ]
    [Fintype EZ] [DecidableEq EZ]
    (GZ : Multigraph VZ EZ) (pZ : Fin 4 → VZ) (hlf : Multigraph.IsLoopFree pZ matchI)
    (RZ BZ : Finset EZ) (hcompl : RZᶜ = BZ)
    (hRZ : GZ.IsPathCover (m := 1) (pZ ∘ pairEmb matchI 0) matchFin2 RZ)
    (hBZ : GZ.IsPathCover (m := 1) (pZ ∘ pairEmb matchI 2) matchFin2 BZ)
    (m : EZ) (hmRZ : m ∈ RZ)
    (huniq : ∀ S : Finset EZ, GZ.IsPathCover (m := 1) (pZ ∘ pairEmb matchI 0) matchFin2 S →
      m ∈ S → S = RZ) :
    P1 GZ pZ m matchI 0 = true := by
  unfold P1
  simp only [hlf, ↓reduceDIte]
  rw [decide_eq_true_eq]
  obtain ⟨hD0, h01_in, h23_in⟩ := orig_decomp_matchI GZ pZ hlf RZ BZ hcompl hRZ hBZ
  let G_I := GZ.completeSide (m := 2) pZ matchI hlf
  let e₀₁ : {e : Sym2 (Fin 4) // e ∈ matchI.pairs} := ⟨s(0, 1), mem_image_of_mem _ (mem_univ 0)⟩
  let e₂₃ : {e : Sym2 (Fin 4) // e ∈ matchI.pairs} := ⟨s(2, 3), mem_image_of_mem _ (mem_univ 2)⟩
  let C₁₀ := RZ.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr e₀₁}
  let C₂₀ := BZ.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr e₂₃}
  have hpairs : (univ : Finset {e : Sym2 (Fin 4) // e ∈ matchI.pairs}) = {e₀₁, e₂₃} := by
    ext ⟨e, he⟩
    simp only [mem_univ, mem_insert, mem_singleton, true_iff, Subtype.ext_iff, e₀₁, e₂₃]
    rcases mem_image.mp he with ⟨⟨k, hk⟩, _, rfl⟩
    match k, hk with
    | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inl Sym2.eq_swap
    | 2, _ => exact Or.inr rfl | 3, _ => exact Or.inr Sym2.eq_swap
  have hset : (univ.filter fun D : Sym2 (Finset (Sum EZ {e : Sym2 (Fin 4) // e ∈ matchI.pairs})) =>
      G_I.IsHamDecomp D ∧ ∃ C₁ C₂, D = s(C₁, C₂) ∧ Sum.inr e₀₁ ∈ C₁ ∧ Sum.inl m ∈ C₁ ∧
        ∀ a : {e : Sym2 (Fin 4) // e ∈ matchI.pairs}, a ≠ e₀₁ → Sum.inr a ∈ C₂) = {s(C₁₀, C₂₀)} := by
    ext D
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hHam, C₁, C₂, rfl, h01, hmC₁, hall2⟩
      have hord : G_I.IsOrderedHamDecomp C₁ C₂ := hHam
      let S₁ : Finset EZ := univ.filter fun e => Sum.inl e ∈ C₁
      have hι : ∀ k : Fin 2, matchI.mate (pairEmb matchI 0 k) = pairEmb matchI 0 (matchFin2.mate k) := by
        intro ⟨k, hk⟩; match k, hk with | 0, _ => rfl | 1, _ => rfl
      have himg : ((univ : Finset (Fin 2)).image fun k =>
          (⟨s(pairEmb matchI 0 k, matchI.mate (pairEmb matchI 0 k)), mem_image_of_mem _ (mem_univ _)⟩ :
            {e : Sym2 (Fin 4) // e ∈ matchI.pairs})) = {e₀₁} := by
        ext ⟨e, he⟩; simp only [mem_image, mem_univ, true_and, mem_singleton, Subtype.ext_iff, e₀₁]
        constructor
        · rintro ⟨⟨k, hk⟩, hke⟩; rw [← hke]
          match k, hk with | 0, _ => rfl | 1, _ => exact Sym2.eq_swap
        · intro h; exact ⟨0, h.symm⟩
      have hC₁_eq : C₁ = S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          ((univ : Finset (Fin 2)).image fun k =>
            ⟨s(pairEmb matchI 0 k, matchI.mate (pairEmb matchI 0 k)), mem_image_of_mem _ (mem_univ _)⟩).map
            ⟨Sum.inr, Sum.inr_injective⟩ := by
        rw [himg]
        ext g
        rcases g with e | a
        · simp [S₁]
        · simp only [mem_union, mem_map, Function.Embedding.coeFn_mk, mem_singleton, reduceCtorEq,
            and_false, exists_false, false_or, exists_eq_left, Sum.inr.injEq]
          by_cases ha : a = e₀₁
          · subst ha; simp [h01]
          · exact iff_of_false (fun hm => Finset.disjoint_left.mp hord.1 hm (hall2 a ha)) (Ne.symm ha)
      obtain ⟨μ', hP', _⟩ :=
        (GZ.completeSide_subset_isPathCover (m := 2) (r := 1) (by omega) pZ matchI hlf
          (pairEmb matchI 0) matchFin2 hι S₁).mp (hC₁_eq ▸ hord.2.2.1)
      rw [perfMatch2_eq_matchFin2 μ'] at hP'
      have hS₁_eq : S₁ = RZ := huniq S₁ hP' (mem_filter.mpr ⟨mem_univ _, hmC₁⟩)
      have hC₁_eq0 : C₁ = C₁₀ := by rw [hC₁_eq, himg, hS₁_eq]; simp [C₁₀]
      have hC₂_eq0 : C₂ = C₂₀ := by
        ext g
        have h1 : g ∈ C₂ ↔ g ∉ C₁ :=
          ⟨fun hm h => Finset.disjoint_left.mp hord.1 h hm,
           fun hn => (mem_union.mp (hord.2.1.symm ▸ mem_univ g)).resolve_left hn⟩
        have h2 : g ∈ C₂₀ ↔ g ∉ C₁₀ :=
          ⟨fun hm h => Finset.disjoint_left.mp hD0.1 h hm,
           fun hn => (mem_union.mp (hD0.2.1.symm ▸ mem_univ g)).resolve_left hn⟩
        rw [h1, h2, hC₁_eq0]
      rw [hC₁_eq0, hC₂_eq0]
    · rintro rfl
      refine ⟨hD0, C₁₀, C₂₀, rfl, h01_in,
        mem_union_left _ (mem_map.mpr ⟨m, hmRZ, rfl⟩), fun a ha => ?_⟩
      have ha23 : a = e₂₃ := by
        have : a ∈ ({e₀₁, e₂₃} : Finset _) := by rw [← hpairs]; exact mem_univ a
        simp only [mem_insert, mem_singleton] at this
        exact this.resolve_left ha
      rw [ha23]; exact h23_in
  refine (congrArg Odd ?_).mpr odd_one
  rw [← card_singleton (s(C₁₀, C₂₀)), ← hset]
  exact card_eq_of_mem_iff _ _ fun D => by
    simp only [mem_filter, mem_univ, true_and]; rfl

/-! ### Theorem 2: Marked 1+1+cut switching (coincident ports allowed!) -/

/-- **Marked Four-Cut 1+1+Cut Switching Theorem** (unconditional on `SimpleGraph V`, coincident ports
allowed, marks allowed to share vertices):
Let `G` be a finite simple 4-regular graph decomposing into edge-disjoint Hamilton cycles `R` and
`B`, separated by a 4-edge cut `(X, Xᶜ)` (`2 ≤ |X|`, `2 ≤ |Xᶜ|`). If three red marks consist of
`mX ∈ R ∩ internalEdges G X`, `mY ∈ R ∩ internalEdges G Xᶜ`, and `mCut ∈ R ∩ cutEdges G X`, then
there exists a second Hamilton cycle `H ≠ R` of `G` containing all three marks `mX`, `mY`, `mCut`. -/
theorem fourCut_one_one_cut_second_hamilton (G : SimpleGraph V) (hreg : IsFourRegularSimple G)
    (R B : Finset (Sym2 V)) (X : Finset V)
    (hR : IsHamiltonCycleEdges G R) (hB : IsHamiltonCycleEdges G B)
    (hdisj : Disjoint R B) (hX2 : 2 ≤ X.card) (hXc2 : 2 ≤ Xᶜ.card)
    (hcut4 : (cutEdges G X).card = 4)
    {mX mY mCut : Sym2 V}
    (hmX : mX ∈ R ∩ internalEdges G X)
    (hmY : mY ∈ R ∩ internalEdges G Xᶜ)
    (hmCut : mCut ∈ R ∩ cutEdges G X) :
    ∃ H : Finset (Sym2 V), IsHamiltonCycleEdges G H ∧ H ≠ R ∧ mX ∈ H ∧ mY ∈ H ∧ mCut ∈ H := by
  obtain ⟨s, hs0⟩ := mkFourCutSetup G hreg hR hB hdisj hX2 hXc2 hcut4 (some ⟨mCut, hmCut⟩)
  have hmCut_eq : s((s.pX 0).1, (s.pY 0).1) = mCut := hs0 ⟨mCut, hmCut⟩ rfl
  let GX := sideMultigraph G X (internalEdges G X) (Subset.refl _) s.vX
  let GY := sideMultigraph G Xᶜ (internalEdges G Xᶜ) (Subset.refl _) s.vY
  let RX : Finset {e : Sym2 V // e ∈ internalEdges G X} := univ.filter fun e => e.1 ∈ R
  let RY : Finset {e : Sym2 V // e ∈ internalEdges G Xᶜ} := univ.filter fun e => e.1 ∈ R
  let BX : Finset {e : Sym2 V // e ∈ internalEdges G X} := univ.filter fun e => e.1 ∈ B
  let BY : Finset {e : Sym2 V // e ∈ internalEdges G Xᶜ} := univ.filter fun e => e.1 ∈ B
  let mX' : {e : Sym2 V // e ∈ internalEdges G X} := ⟨mX, (mem_inter.mp hmX).2⟩
  let mY' : {e : Sym2 V // e ∈ internalEdges G Xᶜ} := ⟨mY, (mem_inter.mp hmY).2⟩
  -- Case 1: alternate marked `0-1` path on `X` or `Y`!
  by_cases hAltX : ∃ SX : Finset {e : Sym2 V // e ∈ internalEdges G X},
      GX.IsPathCover (m := 1) (s.pX ∘ pairEmb matchI 0) matchFin2 SX ∧ mX' ∈ SX ∧ SX ≠ RX
  · obtain ⟨SX, hSX, hmSX, hne⟩ := hAltX
    obtain ⟨hHam, hHne, hYsub, hCsub, hXsub⟩ := splice_alt_X_path G s hSX hne
    exact ⟨_, hHam, hHne, hXsub (mem_map.mpr ⟨mX', hmSX, rfl⟩), hYsub hmY, hCsub hmCut⟩
  by_cases hAltY : ∃ SY : Finset {e : Sym2 V // e ∈ internalEdges G Xᶜ},
      GY.IsPathCover (m := 1) (s.pY ∘ pairEmb matchI 0) matchFin2 SY ∧ mY' ∈ SY ∧ SY ≠ RY
  · obtain ⟨SY, hSY, hmSY, hne⟩ := hAltY
    obtain ⟨hHam, hHne, hXsub, hCsub, hYsub⟩ := splice_alt_Y_path G s hSY hne
    exact ⟨_, hHam, hHne, hXsub hmX, hYsub (mem_map.mpr ⟨mY', hmSY, rfl⟩), hCsub hmCut⟩
  -- Unique marked `0-1` paths on BOTH sides → `P1_X(I, 0) = true` and `P1_Y(I, 0) = true`!
  push Not at hAltX hAltY
  have hP1X_I : P1 GX s.pX mX' matchI 0 = true :=
    unique_01_path_implies_P1_matchI GX s.pX s.hlf_X RX BX s.hRX_compl s.hRX_cov s.hBX_cov
      mX' (mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hmX).1⟩) hAltX
  have hP1Y_I : P1 GY s.pY mY' matchI 0 = true :=
    unique_01_path_implies_P1_matchI GY s.pY s.hlf_Y RY BY s.hRY_compl s.hRY_cov s.hBY_cov
      mY' (mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hmY).1⟩) hAltY
  have hX3 : 3 ≤ Fintype.card {v : V // v ∈ X} := by have := s.hX4; omega
  have hY3 : 3 ≤ Fintype.card {v : V // v ∈ Xᶜ} := by have := s.hY4; omega
  have hDX_xor : xor (D1 GX s.pX mX' matchII) (D1 GX s.pX mX' matchIII) = true := by
    rw [← singleMark_parity_eq GX hX3 s.pX s.hGX_deg mX' matchI matchII matchIII
      matchI_ne_matchII.symm matchI_ne_matchIII.symm matchII_ne_matchIII 0, hP1X_I]
  have hDY_xor : xor (D1 GY s.pY mY' matchII) (D1 GY s.pY mY' matchIII) = true := by
    rw [← singleMark_parity_eq GY hY3 s.pY s.hGY_deg mY' matchI matchII matchIII
      matchI_ne_matchII.symm matchI_ne_matchIII.symm matchII_ne_matchIII 0, hP1Y_I]
  -- Helper extracting a marked 2-path cover from `D1 = true`.
  have hcovX : ∀ t : PerfMatch 4, D1 GX s.pX mX' t = true →
      ∃ SX, GX.IsPathCover (m := 2) s.pX t SX ∧ mX' ∈ SX := by
    intro t ht; unfold D1 at ht
    rcases of_decide_eq_true ht with ⟨k, hk⟩
    obtain ⟨SX, hSX⟩ := Finset.card_pos.mp (hk.symm ▸ (by omega : 0 < 2 * k + 1))
    rcases (mem_filter.mp hSX).2 with ⟨hP, hm, _⟩; exact ⟨SX, hP, hm⟩
  have hcovY : ∀ t : PerfMatch 4, D1 GY s.pY mY' t = true →
      ∃ SY, GY.IsPathCover (m := 2) s.pY t SY ∧ mY' ∈ SY := by
    intro t ht; unfold D1 at ht
    rcases of_decide_eq_true ht with ⟨k, hk⟩
    obtain ⟨SY, hSY⟩ := Finset.card_pos.mp (hk.symm ▸ (by omega : 0 < 2 * k + 1))
    rcases (mem_filter.mp hSY).2 with ⟨hP, hm, _⟩; exact ⟨SY, hP, hm⟩
  -- Case split on the odd cross types `(TX, TY)` in `{II, III} × {II, III}`!
  have hsplice_all4 : ∀ {tX tY : PerfMatch 4}, tX ≠ tY →
      D1 GX s.pX mX' tX = true → D1 GY s.pY mY' tY = true →
      ∃ H : Finset (Sym2 V), IsHamiltonCycleEdges G H ∧ H ≠ R ∧ mX ∈ H ∧ mY ∈ H ∧ mCut ∈ H := by
    intro tX tY hne htX htY
    obtain ⟨SX, hSX, hmSX⟩ := hcovX tX htX
    obtain ⟨SY, hSY, hmSY⟩ := hcovY tY htY
    obtain ⟨hHam, hHne, hXsub, hYsub, hCsub⟩ :=
      splice_two_covers_fourCut G s hR hB hdisj hX2 hXc2 hcut4 hreg hne hSX hSY
    exact ⟨_, hHam, hHne, hXsub (mem_map.mpr ⟨mX', hmSX, rfl⟩),
      hYsub (mem_map.mpr ⟨mY', hmSY, rfl⟩), hCsub (mem_inter.mp hmCut).2⟩
  -- Helper splicing along a cross matching `U ∈ {II, III}` at pair `0 ↔ U.mate 0`.
  have hsplice_cross0 : ∀ U : PerfMatch 4, U ≠ matchI →
      P1 GX s.pX mX' U 0 = true → P1 GY s.pY mY' U 0 = true →
      ∃ H : Finset (Sym2 V), IsHamiltonCycleEdges G H ∧ H ≠ R ∧ mX ∈ H ∧ mY ∈ H ∧ mCut ∈ H := by
    intro U hUI hPXU hPYU
    obtain ⟨SX, hSX, hmSX⟩ := path_of_P1_true hPXU
    obtain ⟨SY, hSY, hmSY⟩ := path_of_P1_true hPYU
    have hnot_ab : s((0 : Fin 4), U.mate 0) ≠ s(0, 1) := by
      rcases perfMatch4_cases U with rfl | rfl | rfl
      · exact absurd rfl hUI
      · decide
      · decide
    obtain ⟨hHam, hHne, hXsub, hYsub, h0in⟩ :=
      splice_switched_pair_fourCut G s hdisj U 0 hnot_ab hSX hSY
    exact ⟨_, hHam, hHne, hXsub (mem_map.mpr ⟨mX', hmSX, rfl⟩),
      hYsub (mem_map.mpr ⟨mY', hmSY, rfl⟩), hmCut_eq ▸ h0in⟩
  cases hX2_d : D1 GX s.pX mX' matchII <;> cases hX3_d : D1 GX s.pX mX' matchIII <;>
    cases hY2_d : D1 GY s.pY mY' matchII <;> cases hY3_d : D1 GY s.pY mY' matchIII
  all_goals try (simp [hX2_d, hX3_d] at hDX_xor)
  all_goals try (simp [hY2_d, hY3_d] at hDY_xor)
  · -- `TX = III, TY = III`
    cases hX1_d : D1 GX s.pX mX' matchI
    · cases hY1_d : D1 GY s.pY mY' matchI
      · -- Both `D1(I) = false`: switch via `U = matchII`!
        have hPX : P1 GX s.pX mX' matchII 0 = true := by
          rw [singleMark_parity_eq GX hX3 s.pX s.hGX_deg mX' matchII matchI matchIII
            matchI_ne_matchII matchII_ne_matchIII.symm matchI_ne_matchIII 0, hX1_d, hX3_d]; rfl
        have hPY : P1 GY s.pY mY' matchII 0 = true := by
          rw [singleMark_parity_eq GY hY3 s.pY s.hGY_deg mY' matchII matchI matchIII
            matchI_ne_matchII matchII_ne_matchIII.symm matchI_ne_matchIII 0, hY1_d, hY3_d]; rfl
        exact hsplice_cross0 matchII matchI_ne_matchII.symm hPX hPY
      · exact hsplice_all4 matchI_ne_matchIII.symm hX3_d hY1_d
    · exact hsplice_all4 matchI_ne_matchIII hX1_d hY3_d
  · -- `TX = III, TY = II`
    exact hsplice_all4 matchII_ne_matchIII.symm hX3_d hY2_d
  · -- `TX = II, TY = III`
    exact hsplice_all4 matchII_ne_matchIII hX2_d hY3_d
  · -- `TX = II, TY = II`
    cases hX1_d : D1 GX s.pX mX' matchI
    · cases hY1_d : D1 GY s.pY mY' matchI
      · -- Both `D1(I) = false`: switch via `U = matchIII`!
        have hPX : P1 GX s.pX mX' matchIII 0 = true := by
          rw [singleMark_parity_eq GX hX3 s.pX s.hGX_deg mX' matchIII matchI matchII
            matchI_ne_matchIII matchII_ne_matchIII matchI_ne_matchII 0, hX1_d, hX2_d]; rfl
        have hPY : P1 GY s.pY mY' matchIII 0 = true := by
          rw [singleMark_parity_eq GY hY3 s.pY s.hGY_deg mY' matchIII matchI matchII
            matchI_ne_matchIII matchII_ne_matchIII matchI_ne_matchII 0, hY1_d, hY2_d]; rfl
        exact hsplice_cross0 matchIII matchI_ne_matchIII.symm hPX hPY
      · exact hsplice_all4 matchI_ne_matchII.symm hX2_d hY1_d
    · exact hsplice_all4 matchI_ne_matchII hX1_d hY2_d

/-! ### Theorems 3 & 4: Aligned-parity 2+1 and repeated-port 2+1 switching -/

/-- **Aligned-Parity 2+1 Switching Theorem** (unconditional on `SimpleGraph V`, coincident ports
allowed, no arm-size bound):
Given a 4-cut setup `s : FourCutSetup G R B X` with two distinct internal red marks `m₁ ≠ m₂` on
`X`, one internal red mark `mY` on `Xᶜ`, and a cross matching `T ∈ {matchII, matchIII}` with
aligned zero completion parity (`PStar_X(T) = false` and `P1_Y(T, 0) = false`), there exists a
second Hamilton cycle `H ≠ R` containing all three marks `m₁`, `m₂`, `mY`. -/
theorem fourCut_aligned_two_one_second_hamilton (G : SimpleGraph V)
    (R B : Finset (Sym2 V)) (X : Finset V)
    (hdisj : Disjoint R B)
    (s : FourCutSetup G R B X)
    {m₁ m₂ mY : Sym2 V}
    (hm₁ : m₁ ∈ R ∩ internalEdges G X)
    (hm₂ : m₂ ∈ R ∩ internalEdges G X)
    (hmY : mY ∈ R ∩ internalEdges G Xᶜ)
    {T : PerfMatch 4} (hT_cross : T = matchII ∨ T = matchIII)
    (halignX : PStar (sideMultigraph G X (internalEdges G X) (Subset.refl _) s.vX) s.pX
      ⟨m₁, (mem_inter.mp hm₁).2⟩ ⟨m₂, (mem_inter.mp hm₂).2⟩ T = false)
    (halignY : P1 (sideMultigraph G Xᶜ (internalEdges G Xᶜ) (Subset.refl _) s.vY) s.pY
      ⟨mY, (mem_inter.mp hmY).2⟩ T 0 = false) :
    ∃ H : Finset (Sym2 V), IsHamiltonCycleEdges G H ∧ H ≠ R ∧ m₁ ∈ H ∧ m₂ ∈ H ∧ mY ∈ H := by
  let GX := sideMultigraph G X (internalEdges G X) (Subset.refl _) s.vX
  let GY := sideMultigraph G Xᶜ (internalEdges G Xᶜ) (Subset.refl _) s.vY
  let RX : Finset {e : Sym2 V // e ∈ internalEdges G X} := univ.filter fun e => e.1 ∈ R
  let RY : Finset {e : Sym2 V // e ∈ internalEdges G Xᶜ} := univ.filter fun e => e.1 ∈ R
  let BX : Finset {e : Sym2 V // e ∈ internalEdges G X} := univ.filter fun e => e.1 ∈ B
  let BY : Finset {e : Sym2 V // e ∈ internalEdges G Xᶜ} := univ.filter fun e => e.1 ∈ B
  let m₁' : {e : Sym2 V // e ∈ internalEdges G X} := ⟨m₁, (mem_inter.mp hm₁).2⟩
  let m₂' : {e : Sym2 V // e ∈ internalEdges G X} := ⟨m₂, (mem_inter.mp hm₂).2⟩
  let mY' : {e : Sym2 V // e ∈ internalEdges G Xᶜ} := ⟨mY, (mem_inter.mp hmY).2⟩
  -- Case 1: alternate marked `0-1` path on `X` or `Y`!
  by_cases hAltX : ∃ SX : Finset {e : Sym2 V // e ∈ internalEdges G X},
      GX.IsPathCover (m := 1) (s.pX ∘ pairEmb matchI 0) matchFin2 SX ∧ m₁' ∈ SX ∧ m₂' ∈ SX ∧ SX ≠ RX
  · obtain ⟨SX, hSX, hm1S, hm2S, hne⟩ := hAltX
    obtain ⟨hHam, hHne, hYsub, _, hXsub⟩ := splice_alt_X_path G s hSX hne
    exact ⟨_, hHam, hHne, hXsub (mem_map.mpr ⟨m₁', hm1S, rfl⟩),
      hXsub (mem_map.mpr ⟨m₂', hm2S, rfl⟩), hYsub hmY⟩
  by_cases hAltY : ∃ SY : Finset {e : Sym2 V // e ∈ internalEdges G Xᶜ},
      GY.IsPathCover (m := 1) (s.pY ∘ pairEmb matchI 0) matchFin2 SY ∧ mY' ∈ SY ∧ SY ≠ RY
  · obtain ⟨SY, hSY, hmSY, hne⟩ := hAltY
    obtain ⟨hHam, hHne, hXsub, _, hYsub⟩ := splice_alt_Y_path G s hSY hne
    exact ⟨_, hHam, hHne, hXsub hm₁, hXsub hm₂, hYsub (mem_map.mpr ⟨mY', hmSY, rfl⟩)⟩
  push Not at hAltX hAltY
  have hX3 : 3 ≤ Fintype.card {v : V // v ∈ X} := by have := s.hX4; omega
  have hY3 : 3 ≤ Fintype.card {v : V // v ∈ Xᶜ} := by have := s.hY4; omega
  -- On `Y`, unique marked `0-1` path gives `P1_Y(I, 0) = true` and `P1_Y(I, 2) = true`!
  have hP1Y_I0 : P1 GY s.pY mY' matchI 0 = true :=
    unique_01_path_implies_P1_matchI GY s.pY s.hlf_Y RY BY s.hRY_compl s.hRY_cov s.hBY_cov
      mY' (mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hmY).1⟩) hAltY
  have hP1Y_I2 : P1 GY s.pY mY' matchI 2 = true := by
    rw [singleMark_parity_eq GY hY3 s.pY s.hGY_deg mY' matchI matchII matchIII
      matchI_ne_matchII.symm matchI_ne_matchIII.symm matchII_ne_matchIII 2,
      ← singleMark_parity_eq GY hY3 s.pY s.hGY_deg mY' matchI matchII matchIII
      matchI_ne_matchII.symm matchI_ne_matchIII.symm matchII_ne_matchIII 0, hP1Y_I0]
  -- Case 2: if `X` has a doubly-marked `2-3` (`cd`) path, splice it with `Y`'s `2-3` path!
  by_cases hCD_X : ∃ SX : Finset {e : Sym2 V // e ∈ internalEdges G X},
      GX.IsPathCover (m := 1) (s.pX ∘ pairEmb matchI 2) matchFin2 SX ∧ m₁' ∈ SX ∧ m₂' ∈ SX
  · obtain ⟨SX, hSX, hm1S, hm2S⟩ := hCD_X
    obtain ⟨SY, hSY, hmSY⟩ := path_of_P1_true hP1Y_I2
    obtain ⟨hHam, hHne, hXsub, hYsub, _⟩ :=
      splice_switched_pair_fourCut G s hdisj matchI 2 (by decide) hSX hSY
    exact ⟨_, hHam, hHne, hXsub (mem_map.mpr ⟨m₁', hm1S, rfl⟩),
      hXsub (mem_map.mpr ⟨m₂', hm2S, rfl⟩), hYsub (mem_map.mpr ⟨mY', hmSY, rfl⟩)⟩
  push Not at hCD_X
  -- Case 3: No doubly-marked `2-3` path on `X`, and unique doubly-marked `0-1` path `RX` → `PStar_X(I) = true`!
  have hPStarX_I : PStar GX s.pX m₁' m₂' matchI = true := by
    unfold PStar
    simp only [s.hlf_X, ↓reduceDIte]
    rw [decide_eq_true_eq]
    obtain ⟨hD0, h01_in, h23_in⟩ := orig_decomp_matchI GX s.pX s.hlf_X RX BX s.hRX_compl s.hRX_cov s.hBX_cov
    let G_I := GX.completeSide (m := 2) s.pX matchI s.hlf_X
    let e₀₁ : {e : Sym2 (Fin 4) // e ∈ matchI.pairs} := ⟨s(0, 1), mem_image_of_mem _ (mem_univ 0)⟩
    let e₂₃ : {e : Sym2 (Fin 4) // e ∈ matchI.pairs} := ⟨s(2, 3), mem_image_of_mem _ (mem_univ 2)⟩
    let C₁₀ := RX.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr e₀₁}
    let C₂₀ := BX.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr e₂₃}
    have hpairs : (univ : Finset {e : Sym2 (Fin 4) // e ∈ matchI.pairs}) = {e₀₁, e₂₃} := by
      ext ⟨e, he⟩
      simp only [mem_univ, mem_insert, mem_singleton, true_iff, Subtype.ext_iff, e₀₁, e₂₃]
      rcases mem_image.mp he with ⟨⟨k, hk⟩, _, rfl⟩
      match k, hk with
      | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inl Sym2.eq_swap
      | 2, _ => exact Or.inr rfl | 3, _ => exact Or.inr Sym2.eq_swap
    have hset : (univ.filter fun D : Sym2 (Finset (Sum {e : Sym2 V // e ∈ internalEdges G X}
          {e : Sym2 (Fin 4) // e ∈ matchI.pairs})) =>
        G_I.IsHamDecomp D ∧ ∃ C₁ C₂, D = s(C₁, C₂) ∧ Sum.inr e₀₁ ∈ C₁ ∧
          (∀ a : {e : Sym2 (Fin 4) // e ∈ matchI.pairs}, a ≠ e₀₁ → Sum.inr a ∈ C₂) ∧
          ((Sum.inl m₁' ∈ C₁ ∧ Sum.inl m₂' ∈ C₁) ∨ (Sum.inl m₁' ∈ C₂ ∧ Sum.inl m₂' ∈ C₂))) =
        {s(C₁₀, C₂₀)} := by
      ext D
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨hHam, C₁, C₂, rfl, h01, hall2, ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩⟩
        · have hord : G_I.IsOrderedHamDecomp C₁ C₂ := hHam
          let S₁ : Finset {e : Sym2 V // e ∈ internalEdges G X} := univ.filter fun e => Sum.inl e ∈ C₁
          have hι : ∀ k : Fin 2, matchI.mate (pairEmb matchI 0 k) = pairEmb matchI 0 (matchFin2.mate k) := by
            intro ⟨k, hk⟩; match k, hk with | 0, _ => rfl | 1, _ => rfl
          have himg : ((univ : Finset (Fin 2)).image fun k =>
              (⟨s(pairEmb matchI 0 k, matchI.mate (pairEmb matchI 0 k)), mem_image_of_mem _ (mem_univ _)⟩ :
                {e : Sym2 (Fin 4) // e ∈ matchI.pairs})) = {e₀₁} := by
            ext ⟨e, he⟩; simp only [mem_image, mem_univ, true_and, mem_singleton, Subtype.ext_iff, e₀₁]
            constructor
            · rintro ⟨⟨k, hk⟩, hke⟩; rw [← hke]
              match k, hk with | 0, _ => rfl | 1, _ => exact Sym2.eq_swap
            · intro h; exact ⟨0, h.symm⟩
          have hC₁_eq : C₁ = S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
              ((univ : Finset (Fin 2)).image fun k =>
                ⟨s(pairEmb matchI 0 k, matchI.mate (pairEmb matchI 0 k)), mem_image_of_mem _ (mem_univ _)⟩).map
                ⟨Sum.inr, Sum.inr_injective⟩ := by
            rw [himg]; ext g; rcases g with e | a
            · simp [S₁]
            · simp only [mem_union, mem_map, Function.Embedding.coeFn_mk, mem_singleton, reduceCtorEq,
                and_false, exists_false, false_or, exists_eq_left, Sum.inr.injEq]
              by_cases ha : a = e₀₁
              · subst ha; simp [h01]
              · exact iff_of_false (fun hm => Finset.disjoint_left.mp hord.1 hm (hall2 a ha)) (Ne.symm ha)
          obtain ⟨μ', hP', _⟩ :=
            (GX.completeSide_subset_isPathCover (m := 2) (r := 1) (by omega) s.pX matchI s.hlf_X
              (pairEmb matchI 0) matchFin2 hι S₁).mp (hC₁_eq ▸ hord.2.2.1)
          rw [perfMatch2_eq_matchFin2 μ'] at hP'
          have hS₁_eq : S₁ = RX := hAltX S₁ hP' (mem_filter.mpr ⟨mem_univ _, hm1⟩) (mem_filter.mpr ⟨mem_univ _, hm2⟩)
          have hC₁_eq0 : C₁ = C₁₀ := by rw [hC₁_eq, himg, hS₁_eq]; simp [C₁₀]
          have hC₂_eq0 : C₂ = C₂₀ := by
            ext g
            have h1 : g ∈ C₂ ↔ g ∉ C₁ :=
              ⟨fun hm h => Finset.disjoint_left.mp hord.1 h hm,
               fun hn => (mem_union.mp (hord.2.1.symm ▸ mem_univ g)).resolve_left hn⟩
            have h2 : g ∈ C₂₀ ↔ g ∉ C₁₀ :=
              ⟨fun hm h => Finset.disjoint_left.mp hD0.1 h hm,
               fun hn => (mem_union.mp (hD0.2.1.symm ▸ mem_univ g)).resolve_left hn⟩
            rw [h1, h2, hC₁_eq0]
          rw [hC₁_eq0, hC₂_eq0]
        · -- Impossible: `C₂` would yield a doubly-marked `2-3` path, contradicting `hCD_X`!
          exfalso
          have hord : G_I.IsOrderedHamDecomp C₁ C₂ := hHam
          let S₂ : Finset {e : Sym2 V // e ∈ internalEdges G X} := univ.filter fun e => Sum.inl e ∈ C₂
          have hι : ∀ k : Fin 2, matchI.mate (pairEmb matchI 2 k) = pairEmb matchI 2 (matchFin2.mate k) := by
            intro ⟨k, hk⟩; match k, hk with | 0, _ => rfl | 1, _ => rfl
          have himg : ((univ : Finset (Fin 2)).image fun k =>
              (⟨s(pairEmb matchI 2 k, matchI.mate (pairEmb matchI 2 k)), mem_image_of_mem _ (mem_univ _)⟩ :
                {e : Sym2 (Fin 4) // e ∈ matchI.pairs})) = {e₂₃} := by
            ext ⟨e, he⟩; simp only [mem_image, mem_univ, true_and, mem_singleton, Subtype.ext_iff, e₂₃]
            constructor
            · rintro ⟨⟨k, hk⟩, hke⟩; rw [← hke]
              match k, hk with | 0, _ => rfl | 1, _ => exact Sym2.eq_swap
            · intro h; exact ⟨0, h.symm⟩
          have he23_ne : e₂₃ ≠ e₀₁ := fun h => by
            have := congrArg Subtype.val h; exact nomatch (by decide : s((2 : Fin 4), 3) ≠ s(0, 1)) this
          have hC₂_eq : C₂ = S₂.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
              ((univ : Finset (Fin 2)).image fun k =>
                ⟨s(pairEmb matchI 2 k, matchI.mate (pairEmb matchI 2 k)), mem_image_of_mem _ (mem_univ _)⟩).map
                ⟨Sum.inr, Sum.inr_injective⟩ := by
            rw [himg]; ext g; rcases g with e | a
            · simp [S₂]
            · simp only [mem_union, mem_map, Function.Embedding.coeFn_mk, mem_singleton, reduceCtorEq,
                and_false, exists_false, false_or, exists_eq_left, Sum.inr.injEq]
              have ha : a = e₀₁ ∨ a = e₂₃ := by
                have : a ∈ ({e₀₁, e₂₃} : Finset _) := by rw [← hpairs]; exact mem_univ a
                simpa using this
              rcases ha with rfl | rfl
              · exact iff_of_false (fun hm => Finset.disjoint_left.mp hord.1 h01 hm) he23_ne
              · simp [hall2 e₂₃ he23_ne]
          obtain ⟨μ', hP', _⟩ :=
            (GX.completeSide_subset_isPathCover (m := 2) (r := 1) (by omega) s.pX matchI s.hlf_X
              (pairEmb matchI 2) matchFin2 hι S₂).mp (hC₂_eq ▸ hord.2.2.2)
          rw [perfMatch2_eq_matchFin2 μ'] at hP'
          exact hCD_X S₂ hP' (mem_filter.mpr ⟨mem_univ _, hm1⟩) (mem_filter.mpr ⟨mem_univ _, hm2⟩)
      · rintro rfl
        refine ⟨hD0, C₁₀, C₂₀, rfl, h01_in, fun a ha => ?_, Or.inl
          ⟨mem_union_left _ (mem_map.mpr ⟨m₁', mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hm₁).1⟩, rfl⟩),
           mem_union_left _ (mem_map.mpr ⟨m₂', mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hm₂).1⟩, rfl⟩)⟩⟩
        have ha23 : a = e₂₃ := by
          have : a ∈ ({e₀₁, e₂₃} : Finset _) := by rw [← hpairs]; exact mem_univ a
          simp only [mem_insert, mem_singleton] at this
          exact this.resolve_left ha
        rw [ha23]; exact h23_in
    refine (congrArg Odd ?_).mpr odd_one
    rw [← card_singleton (s(C₁₀, C₂₀)), ← hset]
    exact card_eq_of_mem_iff _ _ fun D => by
      simp only [mem_filter, mem_univ, true_and]; rfl
  -- Step 4: Pick the OTHER cross matching `U ∈ {II, III} \ {T}`!
  -- Both `PStar_X(U) = true` AND `∀ i, P1_Y(U, i) = true`!
  let U : PerfMatch 4 := if T = matchII then matchIII else matchII
  have hPStarX_U : PStar GX s.pX m₁' m₂' U = true := by
    have hsum := doubleMark_sum_zero GX hX3 s.pX s.hGX_deg m₁' m₂'
    rcases hT_cross with rfl | rfl
    · simp only [U, ↓reduceIte]
      rw [hPStarX_I, halignX] at hsum
      cases h : PStar GX s.pX m₁' m₂' matchIII <;> simp_all
    · simp only [U, matchII_ne_matchIII.symm, ↓reduceIte]
      rw [hPStarX_I, halignX] at hsum
      cases h : PStar GX s.pX m₁' m₂' matchII <;> simp_all
  have hP1Y_U : ∀ i : Fin 4, P1 GY s.pY mY' U i = true := by
    intro i
    rcases hT_cross with rfl | rfl
    · have hsum := singleMark_sum_zero GY hY3 s.pY s.hGY_deg mY' 0 0 i
      simp only [U, ↓reduceIte]
      rw [hP1Y_I0, halignY] at hsum
      cases h : P1 GY s.pY mY' matchIII i <;> simp_all
    · have hsum := singleMark_sum_zero GY hY3 s.pY s.hGY_deg mY' 0 i 0
      simp only [U, matchII_ne_matchIII.symm, ↓reduceIte]
      rw [hP1Y_I0, halignY] at hsum
      cases h : P1 GY s.pY mY' matchII i <;> simp_all
  -- Extract a doubly-marked spanning 1-path on `X` for some pair `(i, U.mate i)` of `U`,
  -- and splice with the matching marked 1-path on `Y`!
  obtain ⟨i, SX, hSX, hm1S, hm2S⟩ := path_of_PStar_true hPStarX_U
  obtain ⟨SY, hSY, hmSY⟩ := path_of_P1_true (hP1Y_U i)
  have hnot_ab : s(i, U.mate i) ≠ s(0, 1) := by
    have hpair_ne : ∀ (M : PerfMatch 4), (M = matchII ∨ M = matchIII) →
        ∀ j : Fin 4, s(j, M.mate j) ≠ s(0, 1) := by
      rintro M (rfl | rfl) j
      · revert j; decide
      · revert j; decide
    have hcasesU : U = matchII ∨ U = matchIII := by
      rcases hT_cross with rfl | rfl <;> simp [U, matchII_ne_matchIII.symm]
    exact hpair_ne U hcasesU i
  obtain ⟨hHam, hHne, hXsub, hYsub, _⟩ := splice_switched_pair_fourCut G s hdisj U i hnot_ab hSX hSY
  exact ⟨_, hHam, hHne, hXsub (mem_map.mpr ⟨m₁', hm1S, rfl⟩),
    hXsub (mem_map.mpr ⟨m₂', hm2S, rfl⟩), hYsub (mem_map.mpr ⟨mY', hmSY, rfl⟩)⟩

/-- **Repeated-Port 2+1 Switching Theorem** (unconditional on `SimpleGraph V`, no arm-size bound):
If two distinct red marks lie in `X` and one red mark lies in `Xᶜ`, and both sides have a
coincident port pair in the same cross matching `T ∈ {matchII, matchIII}` (i.e. `¬ IsLoopFree pX T`
and `¬ IsLoopFree pY T`), then there exists a second Hamilton cycle `H ≠ R` containing all three
marks. -/
theorem fourCut_repeated_ports_two_one_second_hamilton (G : SimpleGraph V)
    (R B : Finset (Sym2 V)) (X : Finset V)
    (hdisj : Disjoint R B)
    (s : FourCutSetup G R B X)
    {m₁ m₂ mY : Sym2 V}
    (hm₁ : m₁ ∈ R ∩ internalEdges G X)
    (hm₂ : m₂ ∈ R ∩ internalEdges G X)
    (hmY : mY ∈ R ∩ internalEdges G Xᶜ)
    {T : PerfMatch 4} (hT_cross : T = matchII ∨ T = matchIII)
    (hrepX : ¬ Multigraph.IsLoopFree s.pX T)
    (hrepY : ¬ Multigraph.IsLoopFree s.pY T) :
    ∃ H : Finset (Sym2 V), IsHamiltonCycleEdges G H ∧ H ≠ R ∧ m₁ ∈ H ∧ m₂ ∈ H ∧ mY ∈ H := by
  have halignX : PStar (sideMultigraph G X (internalEdges G X) (Subset.refl _) s.vX) s.pX
      ⟨m₁, (mem_inter.mp hm₁).2⟩ ⟨m₂, (mem_inter.mp hm₂).2⟩ T = false := by
    unfold PStar; simp [hrepX]
  have halignY : P1 (sideMultigraph G Xᶜ (internalEdges G Xᶜ) (Subset.refl _) s.vY) s.pY
      ⟨mY, (mem_inter.mp hmY).2⟩ T 0 = false := by
    unfold P1; simp [hrepY]
  exact fourCut_aligned_two_one_second_hamilton G R B X hdisj s hm₁ hm₂ hmY hT_cross
    halignX halignY

end FourCutGraph

end FourCut

end Sheehan
