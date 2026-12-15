module

public import D6.Core.OPathFree
public import D6.ProfileSortD6_Stage3

/-!
# D6.E2Helpers_D6

Profile-set equivalences (`S11_set`, `S10_set`, `S01_set`) on `ProfileSortedWitness`
and reusable `C6Free` obstruction lemmas (`(e2-i)`, `(e2-ii)`, `E(G'[O]) = ∅` at
`r₀ ≥ 10`, `|O_match| ≤ 2` at `r₀ = 9`, and common-neighborhood / defect helpers).
-/

namespace D6

open scoped Classical
open SimpleGraph Finset

@[expose] public section

section ProfileSets

lemma mem_S11_iff_pw {Δ T : ℕ} (w : ProfileSortedWitness Δ T) {s : Fin w.n'} :
    s ∈ S11_set w.toReducedWitness ↔ 2 ≤ s.1 ∧ s.1 < 2 + w.k11 := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have hsum := w.hk_sum
  simp only [S11_set, Finset.mem_filter, mem_S_set]
  constructor
  · rintro ⟨⟨hs2, hslt⟩, h0, h1⟩
    refine ⟨hs2, ?_⟩
    by_contra hge
    have hge' : 2 + w.k11 ≤ s.1 := by omega
    by_cases h10 : s.1 < 2 + w.k11 + w.k10
    · let i := s.1 - (2 + w.k11)
      have hi : i < w.k10 := by omega
      have hs_eq : s = ⟨2 + w.k11 + i, by have := w.hr₀_le_n'; omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hbad := (w.hk10_adj i hi).2
      rw [← hs_eq] at hbad
      exact hbad (by convert h1)
    · let i := s.1 - (2 + w.k11 + w.k10)
      have hi : i < w.k01 := by omega
      have hs_eq : s = ⟨2 + w.k11 + w.k10 + i, by have := w.hr₀_le_n'; omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hbad := (w.hk01_adj i hi).1
      rw [← hs_eq] at hbad
      exact hbad (by convert h0)
  · rintro ⟨hs2, hslt⟩
    let i := s.1 - 2
    have hi : i < w.k11 := by omega
    have hs_eq : s = ⟨2 + i, by have := w.hr₀_le_n'; omega⟩ := Fin.ext (by dsimp; omega)
    have hadj := w.hk11_adj i hi
    refine ⟨⟨hs2, by omega⟩, ?_, ?_⟩
    · simpa [hs_eq] using hadj.1
    · simpa [hs_eq] using hadj.2

lemma mem_S10_iff_pw {Δ T : ℕ} (w : ProfileSortedWitness Δ T) {s : Fin w.n'} :
    s ∈ S10_set w.toReducedWitness ↔ 2 + w.k11 ≤ s.1 ∧ s.1 < 2 + w.k11 + w.k10 := by
  have hsum := w.hk_sum
  simp only [S10_set, Finset.mem_filter, mem_S_set]
  constructor
  · rintro ⟨⟨hs2, hslt⟩, h0, h1⟩
    by_cases hlt : s.1 < 2 + w.k11
    · exfalso
      let i := s.1 - 2
      have hi : i < w.k11 := by omega
      have hs_eq : s = ⟨2 + i, by have := w.hr₀_le_n'; omega⟩ := Fin.ext (by dsimp; omega)
      have hbad := (w.hk11_adj i hi).2
      rw [← hs_eq] at hbad
      exact h1 (by convert hbad)
    · refine ⟨by omega, ?_⟩
      by_contra hge
      let i := s.1 - (2 + w.k11 + w.k10)
      have hi : i < w.k01 := by omega
      have hs_eq : s = ⟨2 + w.k11 + w.k10 + i, by have := w.hr₀_le_n'; omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hbad := (w.hk01_adj i hi).1
      rw [← hs_eq] at hbad
      exact hbad (by convert h0)
  · rintro ⟨hge, hlt⟩
    let i := s.1 - (2 + w.k11)
    have hi : i < w.k10 := by omega
    have hs_eq : s = ⟨2 + w.k11 + i, by have := w.hr₀_le_n'; omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hadj := w.hk10_adj i hi
    refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
    · simpa [hs_eq] using hadj.1
    · simpa [hs_eq] using hadj.2

lemma mem_S01_iff_pw {Δ T : ℕ} (w : ProfileSortedWitness Δ T) {s : Fin w.n'} :
    s ∈ S01_set w.toReducedWitness ↔ 2 + w.k11 + w.k10 ≤ s.1 ∧ s.1 < w.r₀ := by
  have hsum := w.hk_sum
  simp only [S01_set, Finset.mem_filter, mem_S_set]
  constructor
  · rintro ⟨⟨hs2, hslt⟩, h0, h1⟩
    refine ⟨?_, hslt⟩
    by_contra hlt
    by_cases h11 : s.1 < 2 + w.k11
    · let i := s.1 - 2
      have hi : i < w.k11 := by omega
      have hs_eq : s = ⟨2 + i, by have := w.hr₀_le_n'; omega⟩ := Fin.ext (by dsimp; omega)
      have hadj := (w.hk11_adj i hi).1
      rw [← hs_eq] at hadj
      exact h0 (by convert hadj)
    · let i := s.1 - (2 + w.k11)
      have hi : i < w.k10 := by omega
      have hs_eq : s = ⟨2 + w.k11 + i, by have := w.hr₀_le_n'; omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hadj := (w.hk10_adj i hi).1
      rw [← hs_eq] at hadj
      exact h0 (by convert hadj)
  · rintro ⟨hge, hlt⟩
    let i := s.1 - (2 + w.k11 + w.k10)
    have hi : i < w.k01 := by omega
    have hs_eq : s = ⟨2 + w.k11 + w.k10 + i, by have := w.hr₀_le_n'; omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hadj := w.hk01_adj i hi
    refine ⟨⟨by omega, hlt⟩, ?_, ?_⟩
    · simpa [hs_eq] using hadj.1
    · simpa [hs_eq] using hadj.2

lemma S11_card_pw {Δ T : ℕ} (w : ProfileSortedWitness Δ T) :
    (S11_set w.toReducedWitness).card = w.k11 := by
  rw [S11_card_eq_k11_count, w.k11_eq_k11_count]

lemma S10_card_pw {Δ T : ℕ} (w : ProfileSortedWitness Δ T) :
    (S10_set w.toReducedWitness).card = w.k10 := by
  rw [← (Finset.card_bij (fun (i : Fin w.k10) _ =>
      (⟨2 + w.k11 + i.1, by have := i.isLt; have := w.hk_sum; have := w.hr₀_le_n'; omega⟩ : Fin w.n'))
      (fun i _ => (mem_S10_iff_pw w).mpr ⟨by dsimp; omega, by have := i.isLt; dsimp; omega⟩)
      (fun i₁ _ i₂ _ h => Fin.ext (by
        have hv := congrArg Fin.val h; dsimp only at hv; omega))
      (fun s hs => by
        have hb := (mem_S10_iff_pw w).mp hs
        refine ⟨⟨s.1 - (2 + w.k11), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩))]
  exact Finset.card_fin w.k10

lemma S01_card_pw {Δ T : ℕ} (w : ProfileSortedWitness Δ T) :
    (S01_set w.toReducedWitness).card = w.k01 := by
  have hpart := S_partition_card w.toReducedWitness
  rw [S11_card_pw, S10_card_pw] at hpart
  have hsum := w.hk_sum
  omega

end ProfileSets

section C6Obstructions

/-- `(e2-i)` point form: two outside vertices sharing `c ∈ S` cannot extend to `a ≠ b ∈ S \ {c}`
    both adjacent to anchor `z ∈ {0, 1}` (`z - a - o₁ - c - o₂ - b - z`). -/
lemma c6free_no_t2m_fork {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G')
    {z a b c o₁ o₂ : Fin w.n'} (hz : z.1 < 2)
    (ha : a ∈ S_set w) (hb : b ∈ S_set w) (hc : c ∈ S_set w)
    (hac : a ≠ c) (hbc : b ≠ c) (hab : a ≠ b)
    (ho₁ : o₁ ∈ O_set w) (ho₂ : o₂ ∈ O_set w) (ho12 : o₁ ≠ o₂)
    (hza : w.G'.Adj z a) (hzb : w.G'.Adj z b)
    (hao1 : w.G'.Adj a o₁) (ho1c : w.G'.Adj o₁ c)
    (hco2 : w.G'.Adj c o₂) (ho2b : w.G'.Adj o₂ b) : False := by
  have ha_b := mem_S_set.mp ha
  have hb_b := mem_S_set.mp hb
  have hc_b := mem_S_set.mp hc
  have ho1_b := mem_O_set.mp ho₁
  have ho2_b := mem_O_set.mp ho₂
  exact c6Free_cycle6 hC6
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
    hac
    (Fin.ne_of_val_ne (by omega))
    hab
    (Fin.ne_of_val_ne (by omega))
    ho12
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
    hbc.symm
    (Fin.ne_of_val_ne (by omega))
    hza hao1 ho1c hco2 ho2b hzb.symm

/-- `(e2-i)` set form: for `o₁ ≠ o₂ ∈ O` sharing `c ∈ S` and anchor `z ∈ {0, 1}`,
    `(N(o₁) ∩ N(z) ∩ S) \ {c}` and `(N(o₂) ∩ N(z) ∩ S) \ {c}` are either empty on one side
    or equal singletons. -/
lemma c6free_common_S_nbr_anchor_dichotomy {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G')
    {z o₁ o₂ c : Fin w.n'} (hz : z.1 < 2)
    (ho₁ : o₁ ∈ O_set w) (ho₂ : o₂ ∈ O_set w) (ho12 : o₁ ≠ o₂)
    (hc : c ∈ S_set w) (ho1c : w.G'.Adj o₁ c) (ho2c : w.G'.Adj o₂ c) :
    let U₁ := ((w.G'.neighborFinset o₁ ∩ w.G'.neighborFinset z) ∩ S_set w).erase c
    let U₂ := ((w.G'.neighborFinset o₂ ∩ w.G'.neighborFinset z) ∩ S_set w).erase c
    U₁ = ∅ ∨ U₂ = ∅ ∨ (∃ u : Fin w.n', U₁ = {u} ∧ U₂ = {u}) := by
  intro U₁ U₂
  by_cases h1 : U₁ = ∅
  · exact Or.inl h1
  · by_cases h2 : U₂ = ∅
    · exact Or.inr (Or.inl h2)
    · right; right
      have hne1 : U₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr h1
      have hne2 : U₂.Nonempty := Finset.nonempty_iff_ne_empty.mpr h2
      obtain ⟨a₀, ha₀⟩ := hne1
      have hall_eq : ∀ a ∈ U₁, ∀ b ∈ U₂, a = b := by
        intro a ha b hb
        by_contra hab
        have ha' := Finset.mem_erase.mp ha
        have hb' := Finset.mem_erase.mp hb
        have haS := (Finset.mem_inter.mp ha'.2).2
        have hbS := (Finset.mem_inter.mp hb'.2).2
        have haz := (Finset.mem_inter.mp (Finset.mem_inter.mp ha'.2).1).2
        have hao1 := (Finset.mem_inter.mp (Finset.mem_inter.mp ha'.2).1).1
        have hbz := (Finset.mem_inter.mp (Finset.mem_inter.mp hb'.2).1).2
        have hbo2 := (Finset.mem_inter.mp (Finset.mem_inter.mp hb'.2).1).1
        exact c6free_no_t2m_fork w hC6 hz haS hbS hc ha'.1 hb'.1 hab ho₁ ho₂ ho12
          ((w.G'.mem_neighborFinset z a).mp haz)
          ((w.G'.mem_neighborFinset z b).mp hbz)
          ((w.G'.mem_neighborFinset o₁ a).mp hao1).symm
          ho1c ho2c.symm
          ((w.G'.mem_neighborFinset o₂ b).mp hbo2)
      obtain ⟨b₀, hb₀⟩ := hne2
      refine ⟨a₀, ?_, ?_⟩
      · exact Finset.eq_singleton_iff_unique_mem.mpr ⟨ha₀, fun a ha =>
          (hall_eq a ha b₀ hb₀).trans (hall_eq a₀ ha₀ b₀ hb₀).symm⟩
      · have ha₀_in2 : a₀ ∈ U₂ := by rw [hall_eq a₀ ha₀ b₀ hb₀]; exact hb₀
        exact Finset.eq_singleton_iff_unique_mem.mpr ⟨ha₀_in2, fun b hb =>
          (hall_eq a₀ ha₀ b hb).symm⟩

/-- Corollary of `(e2-i)`: if `o₁ ≠ o₂ ∈ O` share `c ∈ S`, they cannot have `|U₁| ≥ 2` and `|U₂| ≥ 1`
    adjacent to the same anchor `z ∈ {0, 1}`. -/
lemma c6free_shared_S_anchor_card_lt {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G')
    {z o₁ o₂ c : Fin w.n'} (hz : z.1 < 2)
    (ho₁ : o₁ ∈ O_set w) (ho₂ : o₂ ∈ O_set w) (ho12 : o₁ ≠ o₂)
    (hc : c ∈ S_set w) (ho1c : w.G'.Adj o₁ c) (ho2c : w.G'.Adj o₂ c)
    (h1 : 2 ≤ (((w.G'.neighborFinset o₁ ∩ w.G'.neighborFinset z) ∩ S_set w).erase c).card)
    (h2 : 1 ≤ (((w.G'.neighborFinset o₂ ∩ w.G'.neighborFinset z) ∩ S_set w).erase c).card) : False := by
  rcases c6free_common_S_nbr_anchor_dichotomy w hC6 hz ho₁ ho₂ ho12 hc ho1c ho2c with
    hE1 | hE2 | ⟨u, hU1, hU2⟩
  · rw [hE1, Finset.card_empty] at h1; omega
  · rw [hE2, Finset.card_empty] at h2; omega
  · rw [hU1, Finset.card_singleton] at h1; omega

/-- Bridge-`C₆` obstruction `0 - a - o - b - 1 - x - 0` for `a, b, x ∈ S` pairwise distinct. -/
lemma c6free_no_bridge_S {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G')
    {a b x o : Fin w.n'}
    (ha : a ∈ S_set w) (hb : b ∈ S_set w) (hx : x ∈ S_set w)
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (ho : o ∈ O_set w)
    (h0a : w.G'.Adj ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ a)
    (hao : w.G'.Adj a o) (hob : w.G'.Adj o b)
    (hb1 : w.G'.Adj b ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩)
    (h1x : w.G'.Adj ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ x)
    (hx0 : w.G'.Adj x ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩) : False := by
  have hr₀ := w.hr₀_ge
  have h0_lt : 0 < w.n' := by have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  have ha_b := mem_S_set.mp ha
  have hb_b := mem_S_set.mp hb
  have hx_b := mem_S_set.mp hx
  have ho_b := mem_O_set.mp ho
  exact c6Free_cycle6 hC6
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    (Fin.ne_of_val_ne (by dsimp [v0, v1]; omega))
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    (Fin.ne_of_val_ne (by omega))
    hab
    (Fin.ne_of_val_ne (by dsimp [v1]; omega))
    hax
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by dsimp [v1]; omega))
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by dsimp [v1]; omega))
    hbx
    (Fin.ne_of_val_ne (by dsimp [v1]; omega))
    h0a hao hob hb1 h1x hx0

/-- Alternating `S10`/`S01` `C₆` via seed `0-1`: `0 - a - o - s - b - 1 - 0`. -/
lemma c6free_no_S10_o_S10_S01_cycle {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G')
    {a s b o : Fin w.n'}
    (ha : a ∈ S_set w) (hs : s ∈ S_set w) (hb : b ∈ S_set w)
    (has : a ≠ s) (hab : a ≠ b) (hsb : s ≠ b)
    (ho : o ∈ O_set w)
    (h0a : w.G'.Adj ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ a)
    (hao : w.G'.Adj a o) (hos : w.G'.Adj o s) (hsb_adj : w.G'.Adj s b)
    (hb1 : w.G'.Adj b ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩) : False := by
  have hr₀ := w.hr₀_ge
  have h0_lt : 0 < w.n' := by have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  have h01 : w.G'.Adj v0 v1 := (w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ w.hseed_mem)
  have ha_b := mem_S_set.mp ha
  have hs_b := mem_S_set.mp hs
  have hb_b := mem_S_set.mp hb
  have ho_b := mem_O_set.mp ho
  exact c6Free_cycle6 hC6
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    (Fin.ne_of_val_ne (by dsimp [v0, v1]; omega))
    (Fin.ne_of_val_ne (by omega))
    has
    hab
    (Fin.ne_of_val_ne (by dsimp [v1]; omega))
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by dsimp [v1]; omega))
    hsb
    (Fin.ne_of_val_ne (by dsimp [v1]; omega))
    (Fin.ne_of_val_ne (by dsimp [v1]; omega))
    h0a hao hos hsb_adj hb1 h01.symm

/-- Symmetric `S01`-`o`-`S01`-`S10` `C₆`: `1 - b₂ - o - b₁ - a - 0 - 1`. -/
lemma c6free_no_S01_o_S01_S10_cycle {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G')
    {a b₁ b₂ o : Fin w.n'}
    (ha : a ∈ S_set w) (hb₁ : b₁ ∈ S_set w) (hb₂ : b₂ ∈ S_set w)
    (hab1 : a ≠ b₁) (hab2 : a ≠ b₂) (hb12 : b₁ ≠ b₂)
    (ho : o ∈ O_set w)
    (h1b2 : w.G'.Adj ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ b₂)
    (hb2o : w.G'.Adj b₂ o) (hob1 : w.G'.Adj o b₁) (hb1a : w.G'.Adj b₁ a)
    (ha0 : w.G'.Adj a ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩) : False := by
  have hr₀ := w.hr₀_ge
  have h0_lt : 0 < w.n' := by have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  have h01 : w.G'.Adj v0 v1 := (w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ w.hseed_mem)
  have ha_b := mem_S_set.mp ha
  have hb1_b := mem_S_set.mp hb₁
  have hb2_b := mem_S_set.mp hb₂
  have ho_b := mem_O_set.mp ho
  exact c6Free_cycle6 hC6
    (Fin.ne_of_val_ne (by dsimp [v1]; omega))
    (Fin.ne_of_val_ne (by dsimp [v1]; omega))
    (Fin.ne_of_val_ne (by dsimp [v1]; omega))
    (Fin.ne_of_val_ne (by dsimp [v1]; omega))
    (Fin.ne_of_val_ne (by dsimp [v0, v1]; omega))
    (Fin.ne_of_val_ne (by omega))
    hb12.symm
    hab2.symm
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    hab1.symm
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    h1b2 hb2o hob1 hb1a ha0 h01

/-- Alternated `0 - a - x - b - 1 - y - 0` completely inside `S`. -/
lemma c6free_no_S_cross_cycle {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G')
    {a b x y : Fin w.n'}
    (ha : a ∈ S_set w) (hb : b ∈ S_set w) (hx : x ∈ S_set w) (hy : y ∈ S_set w)
    (hax : a ≠ x) (hab : a ≠ b) (hay : a ≠ y)
    (hxb : x ≠ b) (hxy : x ≠ y) (hby : b ≠ y)
    (h0a : w.G'.Adj ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ a)
    (hax_adj : w.G'.Adj a x) (hxb_adj : w.G'.Adj x b)
    (hb1 : w.G'.Adj b ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩)
    (h1y : w.G'.Adj ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ y)
    (hy0 : w.G'.Adj y ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩) : False := by
  have hr₀ := w.hr₀_ge
  have h0_lt : 0 < w.n' := by have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  have ha_b := mem_S_set.mp ha
  have hb_b := mem_S_set.mp hb
  have hx_b := mem_S_set.mp hx
  have hy_b := mem_S_set.mp hy
  exact c6Free_cycle6 hC6
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    (Fin.ne_of_val_ne (by dsimp [v0, v1]; omega))
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    hax hab (Fin.ne_of_val_ne (by dsimp [v1]; omega)) hay
    hxb (Fin.ne_of_val_ne (by dsimp [v1]; omega)) hxy
    (Fin.ne_of_val_ne (by dsimp [v1]; omega)) hby
    (Fin.ne_of_val_ne (by dsimp [v1]; omega))
    h0a hax_adj hxb_adj hb1 h1y hy0

/-- Three outside vertices + three `S` vertices cycle: `o₁ - a - o₂ - b₂ - o₃ - b₁ - o₁`. -/
lemma c6free_no_O3_S3_cycle {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G')
    {o₁ o₂ o₃ a b₁ b₂ : Fin w.n'}
    (ho₁ : o₁ ∈ O_set w) (ho₂ : o₂ ∈ O_set w) (ho₃ : o₃ ∈ O_set w)
    (h12 : o₁ ≠ o₂) (h13 : o₁ ≠ o₃) (h23 : o₂ ≠ o₃)
    (ha : a ∈ S_set w) (hb₁ : b₁ ∈ S_set w) (hb₂ : b₂ ∈ S_set w)
    (hab1 : a ≠ b₁) (hab2 : a ≠ b₂) (hb12 : b₁ ≠ b₂)
    (ho1a : w.G'.Adj o₁ a) (hao2 : w.G'.Adj a o₂)
    (ho2b2 : w.G'.Adj o₂ b₂) (hb2o3 : w.G'.Adj b₂ o₃)
    (ho3b1 : w.G'.Adj o₃ b₁) (hb1o1 : w.G'.Adj b₁ o₁) : False := by
  have ho1_b := mem_O_set.mp ho₁
  have ho2_b := mem_O_set.mp ho₂
  have ho3_b := mem_O_set.mp ho₃
  have ha_b := mem_S_set.mp ha
  have hb1_b := mem_S_set.mp hb₁
  have hb2_b := mem_S_set.mp hb₂
  exact c6Free_cycle6 hC6
    (Fin.ne_of_val_ne (by omega))
    h12
    (Fin.ne_of_val_ne (by omega))
    h13
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
    hab2
    (Fin.ne_of_val_ne (by omega))
    hab1
    (Fin.ne_of_val_ne (by omega))
    h23
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
    hb12.symm
    (Fin.ne_of_val_ne (by omega))
    ho1a hao2 ho2b2 hb2o3 ho3b1 hb1o1

/-- Defect-inequality contradiction at `Δ = 6` along an `O-O` edge `o₁ - o₂`:
    if `w.G'.degree o₁ ≤ w.r₀ - 6` (`6 ≤ w.r₀ ≤ 12`) and `N(o₁) ∩ S ⊆ N(o₂) ∩ S`, then `False`. -/
lemma c6free_defect_O_edge_sub_contradiction {T : ℕ} (w : ReducedWitness 6 T)
    (hr₀_ge : 6 ≤ w.r₀) (hr₀_le : w.r₀ ≤ 12) {o₁ o₂ : Fin w.n'}
    (ho₁ : o₁ ∈ O_set w) (hadj : w.G'.Adj o₁ o₂)
    (hdeg : w.G'.degree o₁ ≤ w.r₀ - 6)
    (hsub : w.G'.neighborFinset o₁ ∩ S_set w ⊆ w.G'.neighborFinset o₂ ∩ S_set w) : False := by
  have ho₁_ge := mem_O_set.mp ho₁
  obtain ⟨s, hs2, hslt, hso₁⟩ := w.houtside_to_S o₁ ho₁_ge
  have hs_adj1 : w.G'.Adj s o₁ := (w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ hso₁)
  have hs_in1 : s ∈ w.G'.neighborFinset o₁ ∩ S_set w :=
    Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o₁ s).mpr hs_adj1.symm, mem_S_set.mpr ⟨hs2, hslt⟩⟩
  have hs_in2 := hsub hs_in1
  have hs_adj2 : w.G'.Adj s o₂ := ((w.G'.mem_neighborFinset o₂ s).mp (Finset.mem_inter.mp hs_in2).1).symm
  have ho₂_inter : o₂ ∈ w.G'.neighborFinset s ∩ w.G'.neighborFinset o₁ :=
    Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset s o₂).mpr hs_adj2,
      (w.G'.mem_neighborFinset o₁ o₂).mpr hadj⟩
  have hinter_pos : 1 ≤ (w.G'.neighborFinset s ∩ w.G'.neighborFinset o₁).card :=
    Finset.card_pos.mpr ⟨o₂, ho₂_inter⟩
  have hdef := reduced_defect_inequality w hso₁
  have hdeg_s := w.hmaxDeg s
  omega

/-- No `O-O` edge can exist at `r₀ ≥ 10` (`Δ = 6, T = 21`) when `C6Free`. -/
lemma c6free_no_O_edge_rge10 {T : ℕ} (w : ReducedWitness 6 T) (hC6 : C6Free w.G')
    (hr₀ : 10 ≤ w.r₀) {o₁ o₂ : Fin w.n'}
    (ho₁ : o₁ ∈ O_set w) (ho₂ : o₂ ∈ O_set w) (hadj : w.G'.Adj o₁ o₂) : False := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  have hdeg_O1 : (w.G'.neighborFinset o₁ ∩ O_set w).card = 1 := by
    have hle := c6free_deg_O_le_one w hC6 (by omega) ho₁
    have hge : 1 ≤ (w.G'.neighborFinset o₁ ∩ O_set w).card :=
      Finset.card_pos.mpr ⟨o₂, Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o₁ o₂).mpr hadj, ho₂⟩⟩
    omega
  have hdeg_O2 : (w.G'.neighborFinset o₂ ∩ O_set w).card = 1 := by
    have hle := c6free_deg_O_le_one w hC6 (by omega) ho₂
    have hge : 1 ≤ (w.G'.neighborFinset o₂ ∩ O_set w).card :=
      Finset.card_pos.mpr ⟨o₁, Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o₂ o₁).mpr hadj.symm, ho₁⟩⟩
    omega
  have hmin1 := reduced_min_degree w o₁
  have hmin2 := reduced_min_degree w o₂
  have hsp1 := deg_O_split w ho₁
  have hsp2 := deg_O_split w ho₂
  have hS1_ge3 : 3 ≤ (w.G'.neighborFinset o₁ ∩ S_set w).card := by omega
  have hS2_ge3 : 3 ≤ (w.G'.neighborFinset o₂ ∩ S_set w).card := by omega
  have side_contra : ∀ (z : Fin w.n'), z.1 < 2 →
      ∀ (A : Finset (Fin w.n')), A ⊆ S_set w → A.card ≤ 5 →
      (∀ x ∈ A, w.G'.Adj z x) →
      (w.G'.neighborFinset o₁ ∪ w.G'.neighborFinset o₂) ∩ S_set w ⊆ A → False := by
    intro z hz A hA_sub hA5 hAz hUA
    have hsub1 : w.G'.neighborFinset o₁ ∩ S_set w ⊆ A := fun x hx =>
      hUA (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hx).1,
        (Finset.mem_inter.mp hx).2⟩)
    have hsub2 : w.G'.neighborFinset o₂ ∩ S_set w ⊆ A := fun x hx =>
      hUA (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hx).1,
        (Finset.mem_inter.mp hx).2⟩)
    have hinter_nonempty : ((w.G'.neighborFinset o₁ ∩ S_set w) ∩ (w.G'.neighborFinset o₂ ∩ S_set w)).Nonempty := by
      have hu := Finset.card_union_add_card_inter (w.G'.neighborFinset o₁ ∩ S_set w)
        (w.G'.neighborFinset o₂ ∩ S_set w)
      have hle_u : ((w.G'.neighborFinset o₁ ∩ S_set w) ∪ (w.G'.neighborFinset o₂ ∩ S_set w)).card ≤ A.card :=
        Finset.card_le_card (Finset.union_subset hsub1 hsub2)
      exact Finset.card_pos.mp (by omega)
    obtain ⟨c, hc⟩ := hinter_nonempty
    have hc1 := Finset.mem_inter.mp (Finset.mem_inter.mp hc).1
    have hc2 := Finset.mem_inter.mp (Finset.mem_inter.mp hc).2
    have hsub_z1 : (w.G'.neighborFinset o₁ ∩ S_set w).erase c ⊆
        ((w.G'.neighborFinset o₁ ∩ w.G'.neighborFinset z) ∩ S_set w).erase c := by
      intro x hx
      have hne := (Finset.mem_erase.mp hx).1
      have hxs := (Finset.mem_erase.mp hx).2
      have hxA := hsub1 hxs
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_inter.mpr
        ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxs).1,
          (w.G'.mem_neighborFinset z x).mpr (hAz x hxA)⟩,
         (Finset.mem_inter.mp hxs).2⟩⟩
    have hsub_z2 : (w.G'.neighborFinset o₂ ∩ S_set w).erase c ⊆
        ((w.G'.neighborFinset o₂ ∩ w.G'.neighborFinset z) ∩ S_set w).erase c := by
      intro x hx
      have hne := (Finset.mem_erase.mp hx).1
      have hxs := (Finset.mem_erase.mp hx).2
      have hxA := hsub2 hxs
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_inter.mpr
        ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxs).1,
          (w.G'.mem_neighborFinset z x).mpr (hAz x hxA)⟩,
         (Finset.mem_inter.mp hxs).2⟩⟩
    have hc1_mem : c ∈ w.G'.neighborFinset o₁ ∩ S_set w := (Finset.mem_inter.mp hc).1
    have hc2_mem : c ∈ w.G'.neighborFinset o₂ ∩ S_set w := (Finset.mem_inter.mp hc).2
    have her1 := Finset.card_erase_add_one hc1_mem
    have her2 := Finset.card_erase_add_one hc2_mem
    have hle1 := Finset.card_le_card hsub_z1
    have hle2 := Finset.card_le_card hsub_z2
    exact c6free_shared_S_anchor_card_lt w hC6 hz ho₁ ho₂ (w.G'.ne_of_adj hadj)
      hc1.2 ((w.G'.mem_neighborFinset o₁ c).mp hc1.1) ((w.G'.mem_neighborFinset o₂ c).mp hc2.1)
      (by omega) (by omega)
  let U := (w.G'.neighborFinset o₁ ∪ w.G'.neighborFinset o₂) ∩ S_set w
  rcases c6free_O_edge_dichotomy w hC6 ho₁ ho₂ hadj with h10 | h01 | ⟨s, _, hUs⟩
  · have h5 : (S10_set w).card ≤ 5 := by have := S11_add_S10_le w; omega
    exact side_contra v0 (by dsimp [v0]; omega) (S10_set w) (Finset.filter_subset _ _) h5
      (fun x hx => (Finset.mem_filter.mp hx).2.1) h10
  · have h5 : (S01_set w).card ≤ 5 := by have := S11_add_S01_le w; omega
    exact side_contra v1 (by dsimp [v1]; omega) (S01_set w) (Finset.filter_subset _ _) h5
      (fun x hx => (Finset.mem_filter.mp hx).2.2) h01
  · have hsub1 : w.G'.neighborFinset o₁ ∩ S_set w ⊆ U := fun x hx =>
      Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hx).1,
        (Finset.mem_inter.mp hx).2⟩
    have hle := Finset.card_le_card hsub1
    dsimp only [U] at hle
    rw [hUs, Finset.card_singleton] at hle
    omega

/-- Double counting helper between finite sets `A` and `B`. -/
private lemma double_count_rel {α β : Type} (A : Finset α) (B : Finset β) (R : α → β → Prop)
    [DecidablePred (fun p : α × β => R p.1 p.2)] :
    (∑ a ∈ A, (B.filter fun b => R a b).card) =
    ∑ b ∈ B, (A.filter fun a => R a b).card := by
  classical
  have h1 : ∀ a ∈ A, (B.filter fun b => R a b).card = ∑ b ∈ B, if R a b then 1 else 0 := by
    intro a _; simp only [Finset.card_filter]
  have h2 : ∀ b ∈ B, (A.filter fun a => R a b).card = ∑ a ∈ A, if R a b then 1 else 0 := by
    intro b _; simp only [Finset.card_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]

/-- At `r₀ = 9` (`Δ = 6, T = 21`), any `O-O` edge `o₁ - o₂` has `2 ≤ deg_S(oᵢ)`, disjoint `S`-neighborhoods,
    and lies inside `S10_set w` or `S01_set w`. -/
lemma c6free_r9_O_edge_props {T : ℕ} (w : ReducedWitness 6 T) (hC6 : C6Free w.G')
    (hr9 : w.r₀ = 9) {o₁ o₂ : Fin w.n'}
    (ho₁ : o₁ ∈ O_set w) (ho₂ : o₂ ∈ O_set w) (hadj : w.G'.Adj o₁ o₂) :
    2 ≤ (w.G'.neighborFinset o₁ ∩ S_set w).card ∧
    2 ≤ (w.G'.neighborFinset o₂ ∩ S_set w).card ∧
    Disjoint (w.G'.neighborFinset o₁ ∩ S_set w) (w.G'.neighborFinset o₂ ∩ S_set w) ∧
    (((w.G'.neighborFinset o₁ ∪ w.G'.neighborFinset o₂) ∩ S_set w) ⊆ S10_set w ∨
     ((w.G'.neighborFinset o₁ ∪ w.G'.neighborFinset o₂) ∩ S_set w) ⊆ S01_set w) := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  have hdegO1 : (w.G'.neighborFinset o₁ ∩ O_set w).card = 1 := by
    have hle := c6free_deg_O_le_one w hC6 (by omega) ho₁
    have hge : 1 ≤ (w.G'.neighborFinset o₁ ∩ O_set w).card :=
      Finset.card_pos.mpr ⟨o₂, Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o₁ o₂).mpr hadj, ho₂⟩⟩
    omega
  have hdegO2 : (w.G'.neighborFinset o₂ ∩ O_set w).card = 1 := by
    have hle := c6free_deg_O_le_one w hC6 (by omega) ho₂
    have hge : 1 ≤ (w.G'.neighborFinset o₂ ∩ O_set w).card :=
      Finset.card_pos.mpr ⟨o₁, Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o₂ o₁).mpr hadj.symm, ho₁⟩⟩
    omega
  have hmin1 := reduced_min_degree w o₁
  have hmin2 := reduced_min_degree w o₂
  have hsp1 := deg_O_split w ho₁
  have hsp2 := deg_O_split w ho₂
  have hS1_ge2 : 2 ≤ (w.G'.neighborFinset o₁ ∩ S_set w).card := by omega
  have hS2_ge2 : 2 ≤ (w.G'.neighborFinset o₂ ∩ S_set w).card := by omega
  let U := (w.G'.neighborFinset o₁ ∪ w.G'.neighborFinset o₂) ∩ S_set w
  have hside : U ⊆ S10_set w ∨ U ⊆ S01_set w := by
    rcases c6free_O_edge_dichotomy w hC6 ho₁ ho₂ hadj with h10 | h01 | ⟨s, _, hUs⟩
    · exact Or.inl h10
    · exact Or.inr h01
    · exfalso
      have hsub1 : w.G'.neighborFinset o₁ ∩ S_set w ⊆ U := fun x hx =>
        Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hx).1,
          (Finset.mem_inter.mp hx).2⟩
      have hle := Finset.card_le_card hsub1
      dsimp only [U] at hle
      rw [hUs, Finset.card_singleton] at hle
      omega
  have hdisj : Disjoint (w.G'.neighborFinset o₁ ∩ S_set w) (w.G'.neighborFinset o₂ ∩ S_set w) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    have hcS := (Finset.mem_inter.mp hc1).2
    have hc1_adj := (w.G'.mem_neighborFinset o₁ c).mp (Finset.mem_inter.mp hc1).1
    have hc2_adj := (w.G'.mem_neighborFinset o₂ c).mp (Finset.mem_inter.mp hc2).1
    have hanc : ∃ z : Fin w.n', z.1 < 2 ∧
        (∀ x ∈ U, w.G'.Adj z x) := by
      rcases hside with h10 | h01
      · exact ⟨v0, by dsimp [v0]; omega, fun x hx => (Finset.mem_filter.mp (h10 hx)).2.1⟩
      · exact ⟨v1, by dsimp [v1]; omega, fun x hx => (Finset.mem_filter.mp (h01 hx)).2.2⟩
    rcases hanc with ⟨z, hz, hz_all⟩
    have hU1_sub : (w.G'.neighborFinset o₁ ∩ S_set w).erase c ⊆
        ((w.G'.neighborFinset o₁ ∩ w.G'.neighborFinset z) ∩ S_set w).erase c := by
      intro x hx
      have hne := (Finset.mem_erase.mp hx).1
      have hxs := (Finset.mem_erase.mp hx).2
      have hxU : x ∈ U := Finset.mem_inter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hxs).1, (Finset.mem_inter.mp hxs).2⟩
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_inter.mpr
        ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxs).1,
          (w.G'.mem_neighborFinset z x).mpr (hz_all x hxU)⟩,
         (Finset.mem_inter.mp hxs).2⟩⟩
    have hU2_sub : (w.G'.neighborFinset o₂ ∩ S_set w).erase c ⊆
        ((w.G'.neighborFinset o₂ ∩ w.G'.neighborFinset z) ∩ S_set w).erase c := by
      intro x hx
      have hne := (Finset.mem_erase.mp hx).1
      have hxs := (Finset.mem_erase.mp hx).2
      have hxU : x ∈ U := Finset.mem_inter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hxs).1, (Finset.mem_inter.mp hxs).2⟩
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_inter.mpr
        ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxs).1,
          (w.G'.mem_neighborFinset z x).mpr (hz_all x hxU)⟩,
         (Finset.mem_inter.mp hxs).2⟩⟩
    have her1 := Finset.card_erase_add_one hc1
    have her2 := Finset.card_erase_add_one hc2
    rcases c6free_common_S_nbr_anchor_dichotomy w hC6 hz ho₁ ho₂ (w.G'.ne_of_adj hadj)
        hcS hc1_adj hc2_adj with hE1 | hE2 | ⟨u, hU1, hU2⟩
    · have h0 := Finset.card_le_card hU1_sub; rw [hE1, Finset.card_empty] at h0; omega
    · have h0 := Finset.card_le_card hU2_sub; rw [hE2, Finset.card_empty] at h0; omega
    · have hle1 := Finset.card_le_card hU1_sub
      have hle2 := Finset.card_le_card hU2_sub
      rw [hU1, Finset.card_singleton] at hle1
      rw [hU2, Finset.card_singleton] at hle2
      have huc : u ≠ c := by
        have hm : u ∈ ((w.G'.neighborFinset o₁ ∩ w.G'.neighborFinset z) ∩ S_set w).erase c := by
          rw [hU1]; simp
        exact (Finset.mem_erase.mp hm).1
      have hu1 : u ∈ w.G'.neighborFinset o₁ ∩ S_set w := by
        have hm : u ∈ ((w.G'.neighborFinset o₁ ∩ w.G'.neighborFinset z) ∩ S_set w).erase c := by
          rw [hU1]; simp
        have hm' := Finset.mem_inter.mp (Finset.mem_erase.mp hm).2
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hm'.1).1, hm'.2⟩
      have hu2 : u ∈ w.G'.neighborFinset o₂ ∩ S_set w := by
        have hm : u ∈ ((w.G'.neighborFinset o₂ ∩ w.G'.neighborFinset z) ∩ S_set w).erase c := by
          rw [hU2]; simp
        have hm' := Finset.mem_inter.mp (Finset.mem_erase.mp hm).2
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hm'.1).1, hm'.2⟩
      have hsub1_pair : w.G'.neighborFinset o₁ ∩ S_set w ⊆ {u, c} := by
        intro x hx
        by_cases hxc : x = c
        · simp [hxc]
        · have hxu : x ∈ ({u} : Finset (Fin w.n')) := by
            rw [← hU1]; exact hU1_sub (Finset.mem_erase.mpr ⟨hxc, hx⟩)
          simp [Finset.mem_singleton.mp hxu]
      have hsub_eq : w.G'.neighborFinset o₁ ∩ S_set w ⊆ w.G'.neighborFinset o₂ ∩ S_set w := by
        intro x hx
        rcases Finset.mem_insert.mp (hsub1_pair hx) with rfl | hxc
        · exact hu2
        · rw [Finset.mem_singleton.mp hxc]; exact hc2
      have hdeg1 : w.G'.degree o₁ = 3 := by
        have hle_p := Finset.card_le_card hsub1_pair
        have hcp := Finset.card_pair huc
        omega
      exact c6free_defect_O_edge_sub_contradiction w (by omega) (by omega) ho₁ hadj (by omega) hsub_eq
  exact ⟨hS1_ge2, hS2_ge2, hdisj, hside⟩

/-- Two disjoint `O-O` edges `{o₁-o₂, o₃-o₄}` with `a ∈ N(o₁)∩N(o₃)∩S`, `b ∈ N(o₂)∩N(o₄)∩S`, `a ≠ b`
    yield `o₁ - a - o₃ - o₄ - b - o₂ - o₁`. -/
lemma c6free_two_O_edges_cycle {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G')
    {o₁ o₂ o₃ o₄ a b : Fin w.n'}
    (ho₁ : o₁ ∈ O_set w) (ho₂ : o₂ ∈ O_set w) (ho₃ : o₃ ∈ O_set w) (ho₄ : o₄ ∈ O_set w)
    (h13 : o₁ ≠ o₃) (h14 : o₁ ≠ o₄) (h23 : o₂ ≠ o₃) (h24 : o₂ ≠ o₄)
    (ho12 : w.G'.Adj o₁ o₂) (ho34 : w.G'.Adj o₃ o₄)
    (ha : a ∈ S_set w) (hb : b ∈ S_set w) (hab : a ≠ b)
    (ho1a : w.G'.Adj o₁ a) (hao3 : w.G'.Adj a o₃)
    (ho4b : w.G'.Adj o₄ b) (hbo2 : w.G'.Adj b o₂) : False := by
  have ho1_b := mem_O_set.mp ho₁
  have ho2_b := mem_O_set.mp ho₂
  have ho3_b := mem_O_set.mp ho₃
  have ho4_b := mem_O_set.mp ho₄
  have ha_b := mem_S_set.mp ha
  have hb_b := mem_S_set.mp hb
  exact c6Free_cycle6 hC6
    (Fin.ne_of_val_ne (by omega))
    h13
    h14
    (Fin.ne_of_val_ne (by omega))
    (w.G'.ne_of_adj ho12)
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
    hab
    (Fin.ne_of_val_ne (by omega))
    (w.G'.ne_of_adj ho34)
    (Fin.ne_of_val_ne (by omega))
    h23.symm
    (Fin.ne_of_val_ne (by omega))
    h24.symm
    (Fin.ne_of_val_ne (by omega))
    ho1a hao3 ho34 ho4b hbo2 ho12.symm

/-- At `r₀ = 9` (`Δ = 6, T = 21`) with `(S01_set w).card ≤ 3`, at most one `O-O` edge exists (`|O_match| ≤ 2`). -/
lemma c6free_r9_O_match_le_two {T : ℕ} (w : ReducedWitness 6 T) (hC6 : C6Free w.G')
    (hr9 : w.r₀ = 9) (hS01_le3 : (S01_set w).card ≤ 3) :
    ((O_set w).filter fun o => (w.G'.neighborFinset o ∩ O_set w).card = 1).card ≤ 2 := by
  let O_match := (O_set w).filter fun o => (w.G'.neighborFinset o ∩ O_set w).card = 1
  have hmatch_even : Even O_match.card := by
    let H := w.G'.induce (O_match : Set (Fin w.n'))
    have hdeg1 : ∀ v : (O_match : Set (Fin w.n')), H.degree v = 1 := by
      intro ⟨o, ho⟩
      have hdegO : (w.G'.neighborFinset o ∩ O_set w).card = 1 := (Finset.mem_filter.mp ho).2
      rw [← H.card_neighborFinset_eq_degree, ← hdegO]
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro ⟨x, hx⟩ hxn
        rw [SimpleGraph.mem_neighborFinset] at hxn
        exact Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o x).mpr hxn, (Finset.mem_filter.mp hx).1⟩
      · intro ⟨x₁, _⟩ _ ⟨x₂, _⟩ _ h; exact Subtype.ext h
      · intro x hx
        have hxO : x ∈ O_set w := (Finset.mem_inter.mp hx).2
        have hox : w.G'.Adj o x := (w.G'.mem_neighborFinset o x).mp (Finset.mem_inter.mp hx).1
        have hx_le := c6free_deg_O_le_one w hC6 (by omega) hxO
        have hx_ge : 1 ≤ (w.G'.neighborFinset x ∩ O_set w).card :=
          Finset.card_pos.mpr ⟨o, Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset x o).mpr hox.symm,
            (Finset.mem_filter.mp ho).1⟩⟩
        have hxM : x ∈ O_match := Finset.mem_filter.mpr ⟨hxO, by omega⟩
        exact ⟨⟨x, hxM⟩, (H.mem_neighborFinset ⟨o, ho⟩ ⟨x, hxM⟩).mpr hox, rfl⟩
    have hsum := H.sum_degrees_eq_twice_card_edges
    have hleft : ∑ v : (O_match : Set (Fin w.n')), H.degree v = O_match.card := by
      calc ∑ v : (O_match : Set (Fin w.n')), H.degree v
          = ∑ _v : (O_match : Set (Fin w.n')), 1 := Finset.sum_congr rfl fun v _ => hdeg1 v
        _ = Fintype.card (O_match : Set (Fin w.n')) := by simp
        _ = O_match.card := Fintype.card_coe O_match
    rw [hleft] at hsum
    exact ⟨H.edgeFinset.card, by omega⟩
  by_contra hgt2
  rw [Nat.even_iff] at hmatch_even
  change ¬ O_match.card ≤ 2 at hgt2
  have hge4 : 4 ≤ O_match.card := by omega
  obtain ⟨o₁, ho1M⟩ := Finset.card_pos.mp (by omega : 0 < O_match.card)
  have ho1O : o₁ ∈ O_set w := (Finset.mem_filter.mp ho1M).1
  have hdeg1 : (w.G'.neighborFinset o₁ ∩ O_set w).card = 1 := (Finset.mem_filter.mp ho1M).2
  obtain ⟨o₂, ho2_in⟩ := Finset.card_pos.mp (by omega : 0 < (w.G'.neighborFinset o₁ ∩ O_set w).card)
  have ho2O : o₂ ∈ O_set w := (Finset.mem_inter.mp ho2_in).2
  have ho12 : w.G'.Adj o₁ o₂ := (w.G'.mem_neighborFinset o₁ o₂).mp (Finset.mem_inter.mp ho2_in).1
  have hdeg2 : (w.G'.neighborFinset o₂ ∩ O_set w).card = 1 := by
    have hle := c6free_deg_O_le_one w hC6 (by omega) ho2O
    have hge : 1 ≤ (w.G'.neighborFinset o₂ ∩ O_set w).card :=
      Finset.card_pos.mpr ⟨o₁, Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o₂ o₁).mpr ho12.symm, ho1O⟩⟩
    omega
  have ho2M : o₂ ∈ O_match := Finset.mem_filter.mpr ⟨ho2O, hdeg2⟩
  have hrem_pos : 0 < ((O_match.erase o₁).erase o₂).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(w.G'.ne_of_adj ho12).symm, ho2M⟩),
        Finset.card_erase_of_mem ho1M]
    omega
  obtain ⟨o₃, ho3_er⟩ := Finset.card_pos.mp hrem_pos
  have ho32 : o₃ ≠ o₂ := (Finset.mem_erase.mp ho3_er).1
  have ho31 : o₃ ≠ o₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ho3_er).2).1
  have ho3M : o₃ ∈ O_match := (Finset.mem_erase.mp (Finset.mem_erase.mp ho3_er).2).2
  have ho3O : o₃ ∈ O_set w := (Finset.mem_filter.mp ho3M).1
  have hdeg3 : (w.G'.neighborFinset o₃ ∩ O_set w).card = 1 := (Finset.mem_filter.mp ho3M).2
  obtain ⟨o₄, ho4_in⟩ := Finset.card_pos.mp (by omega : 0 < (w.G'.neighborFinset o₃ ∩ O_set w).card)
  have ho4O : o₄ ∈ O_set w := (Finset.mem_inter.mp ho4_in).2
  have ho34 : w.G'.Adj o₃ o₄ := (w.G'.mem_neighborFinset o₃ o₄).mp (Finset.mem_inter.mp ho4_in).1
  have ho41 : o₄ ≠ o₁ := by
    intro heq
    have ho3_in1 : o₃ ∈ w.G'.neighborFinset o₁ ∩ O_set w :=
      Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o₁ o₃).mpr (heq ▸ ho34.symm), ho3O⟩
    have hu : (w.G'.neighborFinset o₁ ∩ O_set w) = {o₂} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨ho2_in, fun x hx =>
        by_contra fun hne => by
          have h2 : 1 < (w.G'.neighborFinset o₁ ∩ O_set w).card :=
            Finset.one_lt_card.mpr ⟨x, hx, o₂, ho2_in, hne⟩
          omega⟩
    rw [hu, Finset.mem_singleton] at ho3_in1
    exact ho32 ho3_in1
  have ho42 : o₄ ≠ o₂ := by
    intro heq
    have ho1_in2 : o₁ ∈ w.G'.neighborFinset o₂ ∩ O_set w :=
      Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o₂ o₁).mpr ho12.symm, ho1O⟩
    have ho3_in2 : o₃ ∈ w.G'.neighborFinset o₂ ∩ O_set w :=
      Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o₂ o₃).mpr (heq ▸ ho34.symm), ho3O⟩
    have h2 : 1 < (w.G'.neighborFinset o₂ ∩ O_set w).card :=
      Finset.one_lt_card.mpr ⟨o₃, ho3_in2, o₁, ho1_in2, ho31⟩
    omega
  obtain ⟨hS1, hS2, hdisj12, hside12⟩ := c6free_r9_O_edge_props w hC6 hr9 ho1O ho2O ho12
  obtain ⟨hS3, hS4, hdisj34, hside34⟩ := c6free_r9_O_edge_props w hC6 hr9 ho3O ho4O ho34
  have edge_in_S10 : ∀ {x y : Fin w.n'},
      2 ≤ (w.G'.neighborFinset x ∩ S_set w).card →
      2 ≤ (w.G'.neighborFinset y ∩ S_set w).card →
      Disjoint (w.G'.neighborFinset x ∩ S_set w) (w.G'.neighborFinset y ∩ S_set w) →
      ((w.G'.neighborFinset x ∪ w.G'.neighborFinset y) ∩ S_set w ⊆ S10_set w ∨
       (w.G'.neighborFinset x ∪ w.G'.neighborFinset y) ∩ S_set w ⊆ S01_set w) →
      w.G'.neighborFinset x ∩ S_set w ⊆ S10_set w ∧ w.G'.neighborFinset y ∩ S_set w ⊆ S10_set w := by
    intro x y hx hy hdj hs
    rcases hs with h10 | h01
    · exact ⟨fun v hv => h10 (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hv).1,
        (Finset.mem_inter.mp hv).2⟩),
        fun v hv => h10 (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hv).1,
        (Finset.mem_inter.mp hv).2⟩)⟩
    · exfalso
      have hsub : (w.G'.neighborFinset x ∩ S_set w) ∪ (w.G'.neighborFinset y ∩ S_set w) ⊆ S01_set w := by
        intro v hv
        rcases Finset.mem_union.mp hv with hv | hv
        · exact h01 (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hv).1,
            (Finset.mem_inter.mp hv).2⟩)
        · exact h01 (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hv).1,
            (Finset.mem_inter.mp hv).2⟩)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdj] at hle
      omega
  obtain ⟨h1_10, h2_10⟩ := edge_in_S10 hS1 hS2 hdisj12 hside12
  obtain ⟨h3_10, h4_10⟩ := edge_in_S10 hS3 hS4 hdisj34 hside34
  have hS10_le5 : (S10_set w).card ≤ 5 := by have := S11_add_S10_le w; omega
  let A₁ := w.G'.neighborFinset o₁ ∩ S_set w
  let A₂ := w.G'.neighborFinset o₂ ∩ S_set w
  let A₃ := w.G'.neighborFinset o₃ ∩ S_set w
  let A₄ := w.G'.neighborFinset o₄ ∩ S_set w
  have hit_of_ge : ∀ x y : Finset (Fin w.n'), x ⊆ S10_set w → y ⊆ S10_set w →
      6 ≤ x.card + y.card → (x ∩ y).Nonempty := by
    intro x y hx hy hsum
    have hle := Finset.card_le_card (Finset.union_subset hx hy)
    have hie := Finset.card_union_add_card_inter x y
    exact Finset.card_pos.mp (by omega)
  -- Since |A₁ ∪ A₂| ≥ 4 and |A₃|, |A₄| ≥ 2 inside |S10| ≤ 5, both A₃ and A₄ meet A₁ ∪ A₂,
  -- and similarly both A₁ and A₂ meet A₃ ∪ A₄.
  have h3_meet_12 : ((A₁ ∪ A₂) ∩ A₃).Nonempty := by
    refine hit_of_ge (A₁ ∪ A₂) A₃ (Finset.union_subset h1_10 h2_10) h3_10 ?_
    rw [Finset.card_union_of_disjoint hdisj12]; dsimp only [A₁, A₂, A₃]; omega
  have h4_meet_12 : ((A₁ ∪ A₂) ∩ A₄).Nonempty := by
    refine hit_of_ge (A₁ ∪ A₂) A₄ (Finset.union_subset h1_10 h2_10) h4_10 ?_
    rw [Finset.card_union_of_disjoint hdisj12]; dsimp only [A₁, A₂, A₄]; omega
  have h1_meet_34 : (A₁ ∩ (A₃ ∪ A₄)).Nonempty := by
    refine hit_of_ge A₁ (A₃ ∪ A₄) h1_10 (Finset.union_subset h3_10 h4_10) ?_
    rw [Finset.card_union_of_disjoint hdisj34]; dsimp only [A₁, A₃, A₄]; omega
  have h2_meet_34 : (A₂ ∩ (A₃ ∪ A₄)).Nonempty := by
    refine hit_of_ge A₂ (A₃ ∪ A₄) h2_10 (Finset.union_subset h3_10 h4_10) ?_
    rw [Finset.card_union_of_disjoint hdisj34]; dsimp only [A₂, A₃, A₄]; omega
  have cross_contra : (A₁ ∩ A₃).Nonempty → (A₂ ∩ A₄).Nonempty → False := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have ha1 := Finset.mem_inter.mp (Finset.mem_inter.mp ha).1
    have ha3 := Finset.mem_inter.mp (Finset.mem_inter.mp ha).2
    have hb2 := Finset.mem_inter.mp (Finset.mem_inter.mp hb).1
    have hb4 := Finset.mem_inter.mp (Finset.mem_inter.mp hb).2
    have hab : a ≠ b := fun heq => Finset.disjoint_left.mp hdisj12
      (Finset.mem_inter.mp ha).1 (heq ▸ (Finset.mem_inter.mp hb).1)
    exact c6free_two_O_edges_cycle w hC6 ho1O ho2O ho3O ho4O ho31.symm ho41.symm ho32.symm ho42.symm
      ho12 ho34 ha1.2 hb2.2 hab
      ((w.G'.mem_neighborFinset o₁ a).mp ha1.1)
      ((w.G'.mem_neighborFinset o₃ a).mp ha3.1).symm
      ((w.G'.mem_neighborFinset o₄ b).mp hb4.1)
      ((w.G'.mem_neighborFinset o₂ b).mp hb2.1).symm
  have cross_contra_sym : (A₁ ∩ A₄).Nonempty → (A₂ ∩ A₃).Nonempty → False := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have ha1 := Finset.mem_inter.mp (Finset.mem_inter.mp ha).1
    have ha4 := Finset.mem_inter.mp (Finset.mem_inter.mp ha).2
    have hb2 := Finset.mem_inter.mp (Finset.mem_inter.mp hb).1
    have hb3 := Finset.mem_inter.mp (Finset.mem_inter.mp hb).2
    have hab : a ≠ b := fun heq => Finset.disjoint_left.mp hdisj12
      (Finset.mem_inter.mp ha).1 (heq ▸ (Finset.mem_inter.mp hb).1)
    exact c6free_two_O_edges_cycle w hC6 ho1O ho2O ho4O ho3O ho41.symm ho31.symm ho42.symm ho32.symm
      ho12 ho34.symm ha1.2 hb2.2 hab
      ((w.G'.mem_neighborFinset o₁ a).mp ha1.1)
      ((w.G'.mem_neighborFinset o₄ a).mp ha4.1).symm
      ((w.G'.mem_neighborFinset o₃ b).mp hb3.1)
      ((w.G'.mem_neighborFinset o₂ b).mp hb2.1).symm
  -- Split on which side a ∈ (A₁ ∪ A₂) ∩ A₃ hits and b ∈ (A₁ ∪ A₂) ∩ A₄ hits
  obtain ⟨a, ha_in⟩ := h3_meet_12
  obtain ⟨b, hb_in⟩ := h4_meet_12
  have ha12 := Finset.mem_union.mp (Finset.mem_inter.mp ha_in).1
  have ha3 := (Finset.mem_inter.mp ha_in).2
  have hb12 := Finset.mem_union.mp (Finset.mem_inter.mp hb_in).1
  have hb4 := (Finset.mem_inter.mp hb_in).2
  rcases ha12 with ha1 | ha2 <;> rcases hb12 with hb1 | hb2
  · -- both A₃ and A₄ meet A₁; then A₂ ∩ (A₃ ∪ A₄) contradicts one of cross_contra / cross_contra_sym!
    obtain ⟨c, hc_in⟩ := h2_meet_34
    have hc2 := (Finset.mem_inter.mp hc_in).1
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hc_in).2 with hc3 | hc4
    · exact cross_contra_sym ⟨b, Finset.mem_inter.mpr ⟨hb1, hb4⟩⟩ ⟨c, Finset.mem_inter.mpr ⟨hc2, hc3⟩⟩
    · exact cross_contra ⟨a, Finset.mem_inter.mpr ⟨ha1, ha3⟩⟩ ⟨c, Finset.mem_inter.mpr ⟨hc2, hc4⟩⟩
  · exact cross_contra ⟨a, Finset.mem_inter.mpr ⟨ha1, ha3⟩⟩ ⟨b, Finset.mem_inter.mpr ⟨hb2, hb4⟩⟩
  · exact cross_contra_sym ⟨b, Finset.mem_inter.mpr ⟨hb1, hb4⟩⟩ ⟨a, Finset.mem_inter.mpr ⟨ha2, ha3⟩⟩
  · -- both A₃ and A₄ meet A₂; then A₁ ∩ (A₃ ∪ A₄) contradicts one!
    obtain ⟨c, hc_in⟩ := h1_meet_34
    have hc1 := (Finset.mem_inter.mp hc_in).1
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hc_in).2 with hc3 | hc4
    · exact cross_contra ⟨c, Finset.mem_inter.mpr ⟨hc1, hc3⟩⟩ ⟨b, Finset.mem_inter.mpr ⟨hb2, hb4⟩⟩
    · exact cross_contra_sym ⟨c, Finset.mem_inter.mpr ⟨hc1, hc4⟩⟩ ⟨a, Finset.mem_inter.mpr ⟨ha2, ha3⟩⟩

end C6Obstructions

end

end D6
