import MathProofs.HasseTreedepth.Pieces
import MathProofs.HasseTreedepth.Modular

/-!
# The color gaps

In the gap of color `i`, modulo `p`, only the petal sets `{lower w i : w ∈ U}` with `|U| = s`
contribute, and each contributes the same nonzero residue.
-/

universe u v

namespace HasseTreedepth

open Elem Finset

section Levels

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {r p s : ℕ} {left right : E → V}

omit [DecidableEq V] [DecidableEq E] in
/-- Petal sets have fewer than `p` elements. -/
theorem card_lt_of_petals {P : Finset (Elem V E r p s)} (hP : ∀ x ∈ P, x.petal = true)
    (hN : (univ.filter (fun x : Elem V E r p s => x.petal = true)).card < p) : P.card < p :=
  lt_of_le_of_lt (Finset.card_le_card
    (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, hP x hx⟩)) hN

theorem petal_of_mem_Opts {ℓ : ℕ} {Pl P : Finset (Elem V E r p s)}
    (hP : P ∈ Opts left right ℓ Pl) {x : Elem V E r p s} (hx : x ∈ P) : x.petal = true :=
  (mem_Avail.1 ((mem_Opts.1 hP).1 hx)).1

/-- In a color gap only lowers are available. -/
theorem lower_of_mem_Opts_color {i : Fin r} {Pl P : Finset (Elem V E r p s)}
    (hP : P ∈ Opts left right i Pl) {x : Elem V E r p s} (hx : x ∈ P) :
    ∃ w, ∃ j : Fin r, x = lower w j ∧ j ≤ i := by
  obtain ⟨hxp, -, hxd⟩ := mem_Avail.1 ((mem_Opts.1 hP).1 hx)
  cases x with
  | lower w j =>
    simp only [down] at hxd
    exact ⟨w, j, rfl, by rw [Fin.le_iff_val_le_val]; omega⟩
  | upper w j =>
    simp only [down] at hxd
    omega
  | pair e a b =>
    simp only [down] at hxd
    split_ifs at hxd <;> omega
  | _ => simp [Elem.petal] at hxp

/-- The contribution of a color gap. -/
theorem color_level (hp : p.Prime) (hsp : s < p)
    (hN : (univ.filter (fun x : Elem V E r p s => x.petal = true)).card < p)
    (i : Fin r) (Pl : Finset (Elem V E r p s))
    (hPl : ∀ x ∈ Pl, ∃ w, ∃ j : Fin r, x = lower w j ∧ j < i)
    (Y : Finset (Elem V E r p s) → ZMod p) :
    ∑ P ∈ Opts left right i Pl,
        ((extCount (prec left right) (Forced i ∪ P) : ℕ) : ZMod p) * Y P =
      (((p - s - 1).factorial * s.factorial * (p - 1).factorial : ℕ) : ZMod p) *
        ∑ U ∈ powersetCard s univ, Y (lowerSet U i) := by
  have hiℓ : (i : ℕ) ≤ r + 2 := by omega
  have hlowNotPl : ∀ w, (lower w i : Elem V E r p s) ∉ Pl := by
    intro w hw
    obtain ⟨w', j, h, hj⟩ := hPl _ hw
    obtain ⟨-, rfl⟩ := Elem.lower.inj h
    exact lt_irrefl _ hj
  have hLA : ∀ U : Finset V, (lowerSet U i : Finset (Elem V E r p s)) ⊆ Avail i Pl := by
    intro U x hx
    obtain ⟨w, -, rfl⟩ := mem_lowerSet.1 hx
    exact mem_Avail.2 ⟨rfl, hlowNotPl w, by simp only [down]; omega⟩
  have hQsub : ∀ {P : Finset (Elem V E r p s)},
      (stickSet (i.castLE (by omega)) : Finset (Elem V E r p s)) ⊆ Forced i ∪ P := by
    intro P x hx
    rw [forced_color]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hstick : ∀ {P : Finset (Elem V E r p s)}, P ⊆ Avail i Pl →
      Separated (prec left right) (stickSet (i.castLE (by omega)))
        ((Forced i ∪ P) \ stickSet (i.castLE (by omega))) := by
    intro P hP
    refine separated_of_gap hiℓ hP hQsub Finset.sdiff_subset fun a ha b _ => ?_
    obtain ⟨a', rfl⟩ := mem_stickSet.1 ha
    exact ⟨not_loc_stick_left _ _ _, not_loc_stick_right _ _ _⟩
  refine sum_split_mod _ _ (fun U => lowerSet U i) ?_ ?_
    (fun P => extCount (prec left right) (Forced i ∪ P)) Y _ ?_ ?_
  · intro U _
    rw [mem_Opts]
    refine ⟨hLA U, fun y hy x hxp _ hxy => ?_⟩
    obtain ⟨w, -, rfl⟩ := mem_lowerSet.1 hy
    rw [prec_iff_loc (by rw [up_of_petal hxp]; simp only [down]; omega)] at hxy
    cases x <;> simp [Loc, Elem.petal] at hxy hxp
  · intro U _ U' _ h
    exact (Finset.map_inj).1 h
  · intro U hU
    have hUc : U.card = s := (Finset.mem_powersetCard.1 hU).2
    have hset : (Forced i ∪ lowerSet U i : Finset (Elem V E r p s)) =
        (univ : Finset Unit).biUnion (fun _ => colorStalk i ∪ lowerSet U i) ∪
          stickSet (i.castLE (by omega)) := by
      ext x
      simp only [forced_color, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        exists_const]
      tauto
    have hblock : (colorStalk i ∪ lowerSet U i : Finset (Elem V E r p s)) ⊆
        Forced i ∪ lowerSet U i := by
      intro x hx
      rw [forced_color]
      rcases Finset.mem_union.1 hx with hx | hx
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
      · exact Finset.mem_union_right _ hx
    rw [hset, extCount_blocks_mod hp univ (fun _ => colorStalk i ∪ lowerSet U i) _
      (card_stickSet _)]
    · rw [Finset.card_univ, Fintype.card_unit, Finset.prod_const, Finset.card_univ,
        Fintype.card_unit, extCount_colorBlock, extCount_stickSet, hUc, Nat.factorial_one]
      push_cast
      ring
    · intro _ _
      rw [Finset.card_union_of_disjoint, card_colorStalk, card_lowerSet, hUc]
      · omega
      · rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨w, -, rfl⟩ := mem_lowerSet.1 hx'
        rw [mem_colorStalk] at hx
        simp at hx
    · intro t _ t' _ h
      exact absurd (Subsingleton.elim t t') h
    · intro _ _
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨a, rfl⟩ := mem_stickSet.1 hx'
      rcases Finset.mem_union.1 hx with hx | hx
      · rw [mem_colorStalk] at hx
        simp at hx
      · obtain ⟨w, -, h⟩ := mem_lowerSet.1 hx
        exact absurd h (by simp)
    · intro t _ t' _ h
      exact absurd (Subsingleton.elim t t') h
    · intro _ _
      refine separated_of_gap hiℓ (hLA U) hblock hQsub fun a _ b hb => ?_
      obtain ⟨b', rfl⟩ := mem_stickSet.1 hb
      exact ⟨not_loc_stick_right _ _ _, not_loc_stick_left _ _ _⟩
  · intro P hP hPbad
    obtain ⟨hPA, -⟩ := mem_Opts.1 hP
    by_cases hforeign : ∃ x ∈ P, ∃ w, ∃ j : Fin r, x = lower w j ∧ j ≠ i
    · obtain ⟨x, hxP, w, j, rfl, hji⟩ := hforeign
      refine prime_dvd_extCount_of_stick hp (Q := stickSet (i.castLE (by omega)))
        (C := {lower w j}) hQsub ?_ (card_stickSet _) ?_ (hstick hPA) ?_
      · rw [Finset.singleton_subset_iff, Finset.mem_sdiff]
        refine ⟨Finset.mem_union_right _ hxP, fun h => ?_⟩
        obtain ⟨a, h⟩ := mem_stickSet.1 h
        exact absurd h (by simp)
      · rw [Finset.card_singleton]
        exact hp.not_dvd_one
      · refine separated_of_gap hiℓ hPA (by
          rw [Finset.singleton_subset_iff]
          exact Finset.mem_union_right _ hxP)
          (fun y hy => (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hy).1).1) fun a ha b hb => ?_
        rw [Finset.mem_singleton] at ha
        subst ha
        have hbS := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hb).1).1
        have hgb := gap_bounds hPA hbS
        have hbne : b ≠ lower w j := fun h => (Finset.mem_sdiff.1 hb).2 (by
          rw [Finset.mem_singleton]
          exact h)
        rcases Finset.mem_union.1 hbS with hbF | hbP
        · rw [forced_color] at hbF
          rcases Finset.mem_union.1 hbF with hbF | hbF
          · obtain ⟨c, rfl⟩ := mem_stickSet.1 hbF
            exact ⟨not_loc_stick_right _ _ _, not_loc_stick_left _ _ _⟩
          · rcases mem_colorStalk.1 hbF with ⟨c, rfl⟩ | rfl
            · refine ⟨by simp [Loc], ?_⟩
              simp only [Loc]
              exact fun h => hji (h.symm)
            · refine ⟨by simp [Loc], ?_⟩
              simp only [Loc]
              exact fun h => hji (h.symm)
        · obtain ⟨w', j', rfl, -⟩ := lower_of_mem_Opts_color hP hbP
          exact ⟨by simp [Loc], by simp [Loc]⟩
    · have hall : ∀ x ∈ P, ∃ w, x = lower w i := by
        intro x hx
        obtain ⟨w, j, rfl, -⟩ := lower_of_mem_Opts_color hP hx
        by_cases hj : j = i
        · exact ⟨w, by rw [hj]⟩
        · exact absurd ⟨lower w j, hx, w, j, rfl, hj⟩ hforeign
      set U : Finset V := univ.filter (fun w => (lower w i : Elem V E r p s) ∈ P) with hUdef
      have hPU : P = lowerSet U i := by
        ext x
        rw [mem_lowerSet]
        constructor
        · intro hx
          obtain ⟨w, rfl⟩ := hall x hx
          exact ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          exact (Finset.mem_filter.1 hw).2
      have hUs : U.card ≠ s := fun h =>
        hPbad U (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, h⟩) hPU.symm
      have hUp : U.card < p := by
        rw [← card_lowerSet U i (E := E) (p := p) (s := s), ← hPU]
        exact card_lt_of_petals (fun x hx => petal_of_mem_Opts hP hx) hN
      refine prime_dvd_extCount_of_stick hp (Q := stickSet (i.castLE (by omega)))
        (C := (Forced i ∪ P) \ stickSet (i.castLE (by omega))) hQsub
        (Finset.Subset.refl _) (card_stickSet _) ?_ (hstick hPA) ?_
      · have hc : ((Forced i ∪ P) \ stickSet (i.castLE (by omega)) :
            Finset (Elem V E r p s)) = colorStalk i ∪ lowerSet U i := by
          ext x
          rw [Finset.mem_sdiff, forced_color, hPU, Finset.mem_union, Finset.mem_union,
            Finset.mem_union]
          constructor
          · rintro ⟨(h | h) | h, hn⟩
            · exact absurd h hn
            · exact Or.inl h
            · exact Or.inr h
          · rintro (h | h)
            · refine ⟨Or.inl (Or.inr h), fun h' => ?_⟩
              obtain ⟨a, rfl⟩ := mem_stickSet.1 h'
              rw [mem_colorStalk] at h
              simp at h
            · refine ⟨Or.inr h, fun h' => ?_⟩
              obtain ⟨a, rfl⟩ := mem_stickSet.1 h'
              obtain ⟨w, -, h⟩ := mem_lowerSet.1 h
              exact absurd h (by simp)
        rw [hc, Finset.card_union_of_disjoint, card_colorStalk, card_lowerSet]
        · intro hdvd
          obtain ⟨c, hc⟩ := hdvd
          rcases c with _ | _ | c
          · omega
          · omega
          · have h2 : p * (c + 1 + 1) = p * c + 2 * p := by ring
            omega
        · rw [Finset.disjoint_left]
          intro x hx hx'
          obtain ⟨w, -, rfl⟩ := mem_lowerSet.1 hx'
          rw [mem_colorStalk] at hx
          simp at hx
      · intro a _ b hb
        exact absurd (Finset.mem_sdiff.1 hb).1 (Finset.mem_sdiff.1 hb).2

end Levels

end HasseTreedepth
