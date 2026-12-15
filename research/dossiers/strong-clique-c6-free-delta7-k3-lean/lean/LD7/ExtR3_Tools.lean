/-
  `LD7/ExtR3_Tools.lean`: Barrier 2–3 (`|U| ∈ {0, 1, 2}`, `Δ = 7`) `ExtR3` structural tools:
  - `c6free_nr_disjoint_of_ge3_ge2` (`CRITIQUE_1D.md` `MAJOR-2`, forked from `LD8/CaseU_Le2_Tools.lean:35-80`)
  - `extR3_nr_indep` & `extR3_k3_cap` (`PROOF_1D_D7.md` §3.1 Lemma D6)
  - `IsP3Clique` & `c6free_p3_clique_nr_bound` (`PROOF_1D_D7.md` §3.2 Lemma D7)
-/

import LD7.ExtR3_Nbhd

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD8

/-- **Tool (2) Disjointness Helper (`CRITIQUE_1D.md` `MAJOR-2`, forked from
    `LD8/CaseU_Le2_Tools.lean:35-80`):** If `r₁ ≠ r₂ ∈ R`, `|A(r₁)| ≥ 3`, `|A(r₂)| ≥ 2`,
    and `F` is `C₆`-free, then `A(r₁)` and `A(r₂)` are disjoint. -/
theorem c6free_nr_disjoint_of_ge3_ge2 {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hC6 : IsC6Free F) (v : W) {r₁ r₂ : W}
    (hr1 : r₁ ∉ insert v (F.neighborFinset v)) (hr2 : r₂ ∉ insert v (F.neighborFinset v))
    (hne : r₁ ≠ r₂)
    (h1_ge3 : 3 ≤ (F.neighborFinset r₁ ∩ F.neighborFinset v).card)
    (h2_ge2 : 2 ≤ (F.neighborFinset r₂ ∩ F.neighborFinset v).card) :
    Disjoint (F.neighborFinset r₁ ∩ F.neighborFinset v) (F.neighborFinset r₂ ∩ F.neighborFinset v) := by
  let N := F.neighborFinset v
  let A : W → Finset W := fun u => F.neighborFinset u ∩ N
  have hr1_ne_v : v ≠ r₁ := fun h => hr1 (by rw [← h]; exact Finset.mem_insert_self v N)
  have hr2_ne_v : v ≠ r₂ := fun h => hr2 (by rw [← h]; exact Finset.mem_insert_self v N)
  have hr1_not_N : r₁ ∉ N := fun h => hr1 (Finset.mem_insert_of_mem h)
  have hr2_not_N : r₂ ∉ N := fun h => hr2 (Finset.mem_insert_of_mem h)
  have hvN : v ∉ N := fun hv => F.loopless.irrefl v ((F.mem_neighborFinset v v).mp hv)
  rw [Finset.disjoint_left]
  intro w₂ hw₂1 hw₂2
  obtain ⟨w₃, hw₃⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hw₂2]; omega : 0 < ((A r₂).erase w₂).card)
  have hw32 : w₃ ≠ w₂ := (Finset.mem_erase.mp hw₃).1
  have hw₃A : w₃ ∈ A r₂ := (Finset.mem_erase.mp hw₃).2
  have hw₁_pos : 0 < (((A r₁).erase w₂).erase w₃).card := by
    have h1 : 2 ≤ ((A r₁).erase w₂).card := by
      rw [Finset.card_erase_of_mem hw₂1]; omega
    by_cases hmem : w₃ ∈ (A r₁).erase w₂
    · rw [Finset.card_erase_of_mem hmem]; omega
    · rw [Finset.erase_eq_of_notMem hmem]; omega
  obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp hw₁_pos
  have hw13 : w₁ ≠ w₃ := (Finset.mem_erase.mp hw₁).1
  have hw12 : w₁ ≠ w₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw₁).2).1
  have hw₁A : w₁ ∈ A r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw₁).2).2
  have hw₁N : w₁ ∈ N := (Finset.mem_inter.mp hw₁A).2
  have hw₂N : w₂ ∈ N := (Finset.mem_inter.mp hw₂1).2
  have hw₃N : w₃ ∈ N := (Finset.mem_inter.mp hw₃A).2
  exact false_of_six_cycle_ld8 hC6 v w₁ r₁ w₂ r₂ w₃
    (fun h => hvN (h ▸ hw₁N)) hr1_ne_v (fun h => hvN (h ▸ hw₂N)) hr2_ne_v (fun h => hvN (h ▸ hw₃N))
    (fun h => hr1_not_N (h ▸ hw₁N)) hw12 (fun h => hr2_not_N (h ▸ hw₁N)) hw13
    (fun h => hr1_not_N (h.symm ▸ hw₂N)) hne (fun h => hr1_not_N (h.symm ▸ hw₃N))
    (fun h => hr2_not_N (h ▸ hw₂N)) hw32.symm (fun h => hr2_not_N (h.symm ▸ hw₃N))
    ((F.mem_neighborFinset v w₁).mp hw₁N)
    ((F.mem_neighborFinset r₁ w₁).mp (Finset.mem_inter.mp hw₁A).1).symm
    ((F.mem_neighborFinset r₁ w₂).mp (Finset.mem_inter.mp hw₂1).1)
    ((F.mem_neighborFinset r₂ w₂).mp (Finset.mem_inter.mp hw₂2).1).symm
    ((F.mem_neighborFinset r₂ w₃).mp (Finset.mem_inter.mp hw₃A).1)
    ((F.mem_neighborFinset v w₃).mp hw₃N).symm

/-- **Lemma D6(1) (`PROOF_1D_D7.md` §3.1, `F₂` Neighborhood Independence):** If `|A(r)| ≥ 3`
    for `r ∉ {v} ∪ N(v)` in an `ExtR3`-free graph `F`, then `A(r)` is an independent set. -/
theorem extR3_nr_indep {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hExt : IsExtR3Free F) (v r : W) (hr : r ∉ insert v (F.neighborFinset v))
    (h3 : 3 ≤ (F.neighborFinset r ∩ F.neighborFinset v).card) :
    ∀ x ∈ F.neighborFinset r ∩ F.neighborFinset v,
    ∀ y ∈ F.neighborFinset r ∩ F.neighborFinset v, ¬ F.Adj x y := by
  intro x hx y hy hxy
  let A := F.neighborFinset r ∩ F.neighborFinset v
  have hxy_ne : x ≠ y := F.ne_of_adj hxy
  have h1 : 1 ≤ ((A.erase x).erase y).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy_ne.symm, hy⟩),
      Finset.card_erase_of_mem hx]
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp h1
  have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
  have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
  have hzA : z ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
  have hv_not_N : v ∉ F.neighborFinset v := fun h => F.loopless.irrefl v ((F.mem_neighborFinset v v).mp h)
  have hv_ne_r : v ≠ r := fun h => hr (by rw [h]; exact Finset.mem_insert_self _ _)
  have hN_ne : ∀ w ∈ A, v ≠ w ∧ r ≠ w := fun w hw => by
    have hwN := (Finset.mem_inter.mp hw).2
    exact ⟨fun h => hv_not_N (h ▸ hwN), fun h => hr (Finset.mem_insert_of_mem (h ▸ hwN))⟩
  have hvx : v ≠ x := (hN_ne x hx).1; have hrx : r ≠ x := (hN_ne x hx).2
  have hvy : v ≠ y := (hN_ne y hy).1; have hry : r ≠ y := (hN_ne y hy).2
  have hvz : v ≠ z := (hN_ne z hzA).1; have hrz : r ≠ z := (hN_ne z hzA).2
  let C₀ : Finset W := {v, r, x, y, z}
  have hC₀_card : C₀.card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hv_ne_r, hvx, hvy, hvz]),
      Finset.card_insert_of_notMem (by simp [hrx, hry, hrz]),
      Finset.card_insert_of_notMem (by simp [hxy_ne, hzx.symm]),
      Finset.card_pair hzy.symm]
  have hnF2 := (hExt C₀ hC₀_card).2.2
  have hv_adj : ∀ w ∈ A, F.Adj v w := fun w hw =>
    (F.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).2
  have hr_adj : ∀ w ∈ A, F.Adj r w := fun w hw =>
    (F.mem_neighborFinset r w).mp (Finset.mem_inter.mp hw).1
  exact hnF2 ⟨v, by simp [C₀], r, by simp [C₀], x, by simp [C₀], y, by simp [C₀], z, by simp [C₀],
    hv_ne_r, hvx, hvy, hvz, hrx, hry, hrz, hxy_ne, hzx.symm, hzy.symm,
    hv_adj x hx, hv_adj y hy, hv_adj z hzA, hr_adj x hx, hr_adj y hy, hr_adj z hzA, hxy⟩

/-- **Lemma D6(2) (`PROOF_1D_D7.md` §3.1, `K₃`-Cap):** If `T ⊆ N_F(v)` is a triangle (`K₃`),
    then `|N_F(r) ∩ T| ≤ 1` for every `r ∉ {v} ∪ N_F(v)`. -/
theorem extR3_k3_cap {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hExt : IsExtR3Free F) (v r : W) (hr : r ∉ insert v (F.neighborFinset v))
    {T : Finset W} (hTN : T ⊆ F.neighborFinset v) (hT3 : T.card = 3)
    (hTK3 : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → F.Adj x y) :
    (F.neighborFinset r ∩ T).card ≤ 1 := by
  by_contra hge2
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (F.neighborFinset r ∩ T).card)
  have hxT := (Finset.mem_inter.mp hx).2; have hyT := (Finset.mem_inter.mp hy).2
  have hrx : F.Adj r x := (F.mem_neighborFinset r x).mp (Finset.mem_inter.mp hx).1
  have hry : F.Adj r y := (F.mem_neighborFinset r y).mp (Finset.mem_inter.mp hy).1
  have hz_pos : 0 < ((T.erase x).erase y).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyT⟩),
      Finset.card_erase_of_mem hxT, hT3]; omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hz_pos
  have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
  have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
  have hzT : z ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
  have hvN : v ∉ F.neighborFinset v := fun h => F.loopless.irrefl v ((F.mem_neighborFinset v v).mp h)
  have hv_ne_r : v ≠ r := fun h => hr (by rw [h]; exact Finset.mem_insert_self _ _)
  have hvr_ne : ∀ w ∈ T, v ≠ w ∧ r ≠ w := fun w hw =>
    ⟨fun h => hvN (h ▸ hTN hw), fun h => hr (Finset.mem_insert_of_mem (h ▸ hTN hw))⟩
  let C₀ : Finset W := {v, r, x, y, z}
  have hC₀_card : C₀.card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hv_ne_r, (hvr_ne x hxT).1, (hvr_ne y hyT).1, (hvr_ne z hzT).1]),
      Finset.card_insert_of_notMem (by simp [(hvr_ne x hxT).2, (hvr_ne y hyT).2, (hvr_ne z hzT).2]),
      Finset.card_insert_of_notMem (by simp [hxy, hzx.symm]), Finset.card_pair hzy.symm]
  have hle7 := (hExt C₀ hC₀_card).1
  let v' : C₀ := ⟨v, by simp [C₀]⟩; let r' : C₀ := ⟨r, by simp [C₀]⟩
  let x' : C₀ := ⟨x, by simp [C₀]⟩; let y' : C₀ := ⟨y, by simp [C₀]⟩; let z' : C₀ := ⟨z, by simp [C₀]⟩
  have hne_vr : v' ≠ r' := fun h => hv_ne_r (congrArg Subtype.val h)
  have hne_vx : v' ≠ x' := fun h => (hvr_ne x hxT).1 (congrArg Subtype.val h)
  have hne_vy : v' ≠ y' := fun h => (hvr_ne y hyT).1 (congrArg Subtype.val h)
  have hne_vz : v' ≠ z' := fun h => (hvr_ne z hzT).1 (congrArg Subtype.val h)
  have hne_rx : r' ≠ x' := fun h => (hvr_ne x hxT).2 (congrArg Subtype.val h)
  have hne_ry : r' ≠ y' := fun h => (hvr_ne y hyT).2 (congrArg Subtype.val h)
  have hne_rz : r' ≠ z' := fun h => (hvr_ne z hzT).2 (congrArg Subtype.val h)
  have hne_xy : x' ≠ y' := fun h => hxy (congrArg Subtype.val h)
  have hne_xz : x' ≠ z' := fun h => hzx.symm (congrArg Subtype.val h)
  have hne_yz : y' ≠ z' := fun h => hzy.symm (congrArg Subtype.val h)
  let E8 : Finset (Sym2 C₀) :=
    {s(v', x'), s(v', y'), s(v', z'), s(x', y'), s(y', z'), s(x', z'), s(r', x'), s(r', y')}
  have hE8_sub : E8 ⊆ (F.induce (C₀ : Set W)).edgeFinset := by
    intro e he
    simp only [E8, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    · exact (F.mem_neighborFinset v x).mp (hTN hxT)
    · exact (F.mem_neighborFinset v y).mp (hTN hyT)
    · exact (F.mem_neighborFinset v z).mp (hTN hzT)
    · exact hTK3 x hxT y hyT hxy
    · exact hTK3 y hyT z hzT hzy.symm
    · exact hTK3 x hxT z hzT hzx.symm
    · exact hrx
    · exact hry
  have hne_pair : ∀ {a b c d : C₀}, (a ≠ c ∧ a ≠ d) ∨ (b ≠ c ∧ b ≠ d) → s(a, b) ≠ s(c, d) := fun h heq => by
    rw [Sym2.eq_iff] at heq
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases heq with ⟨hac, hbd⟩ | ⟨had, hbc⟩
    · exact h1 hac
    · exact h2 had
    · exact h2 hbd
    · exact h1 hbc
  have hE8_card : E8.card = 8 := by
    have hp1 : s(v', x') ∉ ({s(v', y'), s(v', z'), s(x', y'), s(y', z'), s(x', z'), s(r', x'), s(r', y')} :
        Finset (Sym2 C₀)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_pair (Or.inr ⟨hne_vx.symm, hne_xy⟩), hne_pair (Or.inr ⟨hne_vx.symm, hne_xz⟩),
        hne_pair (Or.inl ⟨hne_vx, hne_vy⟩), hne_pair (Or.inl ⟨hne_vy, hne_vz⟩),
        hne_pair (Or.inl ⟨hne_vx, hne_vz⟩), hne_pair (Or.inl ⟨hne_vr, hne_vx⟩),
        hne_pair (Or.inl ⟨hne_vr, hne_vy⟩)⟩
    have hp2 : s(v', y') ∉ ({s(v', z'), s(x', y'), s(y', z'), s(x', z'), s(r', x'), s(r', y')} :
        Finset (Sym2 C₀)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_pair (Or.inr ⟨hne_vy.symm, hne_yz⟩), hne_pair (Or.inl ⟨hne_vx, hne_vy⟩),
        hne_pair (Or.inl ⟨hne_vy, hne_vz⟩), hne_pair (Or.inl ⟨hne_vx, hne_vz⟩),
        hne_pair (Or.inl ⟨hne_vr, hne_vx⟩), hne_pair (Or.inl ⟨hne_vr, hne_vy⟩)⟩
    have hp3 : s(v', z') ∉ ({s(x', y'), s(y', z'), s(x', z'), s(r', x'), s(r', y')} :
        Finset (Sym2 C₀)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_pair (Or.inl ⟨hne_vx, hne_vy⟩), hne_pair (Or.inl ⟨hne_vy, hne_vz⟩),
        hne_pair (Or.inl ⟨hne_vx, hne_vz⟩), hne_pair (Or.inl ⟨hne_vr, hne_vx⟩),
        hne_pair (Or.inl ⟨hne_vr, hne_vy⟩)⟩
    have hp4 : s(x', y') ∉ ({s(y', z'), s(x', z'), s(r', x'), s(r', y')} :
        Finset (Sym2 C₀)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_pair (Or.inl ⟨hne_xy, hne_xz⟩), hne_pair (Or.inr ⟨hne_xy.symm, hne_yz⟩),
        hne_pair (Or.inr ⟨hne_ry.symm, hne_xy.symm⟩), hne_pair (Or.inl ⟨hne_rx.symm, hne_xy⟩)⟩
    have hp5 : s(y', z') ∉ ({s(x', z'), s(r', x'), s(r', y')} : Finset (Sym2 C₀)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_pair (Or.inl ⟨hne_xy.symm, hne_yz⟩),
        hne_pair (Or.inl ⟨hne_ry.symm, hne_xy.symm⟩), hne_pair (Or.inr ⟨hne_rz.symm, hne_yz.symm⟩)⟩
    have hp6 : s(x', z') ∉ ({s(r', x'), s(r', y')} : Finset (Sym2 C₀)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_pair (Or.inr ⟨hne_rz.symm, hne_xz.symm⟩), hne_pair (Or.inl ⟨hne_rx.symm, hne_xy⟩)⟩
    dsimp only [E8]
    rw [Finset.card_insert_of_notMem hp1, Finset.card_insert_of_notMem hp2,
      Finset.card_insert_of_notMem hp3, Finset.card_insert_of_notMem hp4,
      Finset.card_insert_of_notMem hp5, Finset.card_insert_of_notMem hp6,
      Finset.card_pair (hne_pair (Or.inr ⟨hne_rx.symm, hne_xy⟩))]
  have h8 := Finset.card_le_card hE8_sub
  omega

/-- `IsP3Clique F R Q`: every distinct pair in `Q ⊆ R` has a common neighbor in `R \ {r₁, r₂}`. -/
def IsP3Clique {W : Type*} (F : SimpleGraph W) (R Q : Finset W) : Prop :=
  Q ⊆ R ∧ Q.Nonempty ∧
  ∀ r₁ ∈ Q, ∀ r₂ ∈ Q, r₁ ≠ r₂ → ∃ r₃ ∈ R, r₃ ≠ r₁ ∧ r₃ ≠ r₂ ∧ F.Adj r₁ r₃ ∧ F.Adj r₃ r₂

/-- **Lemma D7 (`PROOF_1D_D7.md` §3.2, `P₃`-Clique Cap):** If `Q ⊆ R` is a nonempty `P₃`-clique
    in `F[R]` (`R` disjoint from `{v} ∪ N_F(v)`) with `|A(r)| ≤ M` for all `r ∈ Q`, then
    `∑ r ∈ Q, |A(r)| ≤ max Q.card M`. -/
theorem c6free_p3_clique_nr_bound {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hC6 : IsC6Free F) (v : W) {R Q : Finset W}
    (hR_disj : ∀ r ∈ R, r ∉ insert v (F.neighborFinset v))
    (hPQ : IsP3Clique F R Q) {M : ℕ}
    (hM : ∀ r ∈ Q, (F.neighborFinset r ∩ F.neighborFinset v).card ≤ M) :
    ∑ r ∈ Q, (F.neighborFinset r ∩ F.neighborFinset v).card ≤ max Q.card M := by
  let N := F.neighborFinset v
  let A : W → Finset W := fun r => F.neighborFinset r ∩ N
  have hvN : v ∉ N := fun h => F.loopless.irrefl v ((F.mem_neighborFinset v v).mp h)
  have hno_cross : ∀ r₁ ∈ Q, ∀ r₂ ∈ Q, r₁ ≠ r₂ →
      ∀ w₁ ∈ A r₁, ∀ w₂ ∈ A r₂, w₁ = w₂ := by
    intro r₁ hr₁ r₂ hr₂ hr12 w₁ hw₁ w₂ hw₂
    by_contra hw12
    obtain ⟨r₃, hr3R, hr31, hr32, h13, h32⟩ := hPQ.2.2 r₁ hr₁ r₂ hr₂ hr12
    have hr1R : r₁ ∈ R := hPQ.1 hr₁
    have hr2R : r₂ ∈ R := hPQ.1 hr₂
    have hw₁N : w₁ ∈ N := (Finset.mem_inter.mp hw₁).2
    have hw₂N : w₂ ∈ N := (Finset.mem_inter.mp hw₂).2
    have hR_ne_v : ∀ r ∈ R, v ≠ r := fun r hr h => hR_disj r hr (by rw [h]; exact Finset.mem_insert_self _ _)
    have hR_ne_N : ∀ r ∈ R, ∀ w ∈ N, r ≠ w := fun r hr w hw h =>
      hR_disj r hr (Finset.mem_insert_of_mem (h ▸ hw))
    exact false_of_six_cycle_ld8 hC6 v w₁ r₁ r₃ r₂ w₂
      (fun h => hvN (h ▸ hw₁N)) (hR_ne_v r₁ hr1R) (hR_ne_v r₃ hr3R)
      (hR_ne_v r₂ hr2R) (fun h => hvN (h ▸ hw₂N))
      (hR_ne_N r₁ hr1R w₁ hw₁N).symm (hR_ne_N r₃ hr3R w₁ hw₁N).symm
      (hR_ne_N r₂ hr2R w₁ hw₁N).symm hw12
      hr31.symm hr12 (hR_ne_N r₁ hr1R w₂ hw₂N)
      hr32 (hR_ne_N r₃ hr3R w₂ hw₂N) (hR_ne_N r₂ hr2R w₂ hw₂N)
      ((F.mem_neighborFinset v w₁).mp hw₁N)
      ((F.mem_neighborFinset r₁ w₁).mp (Finset.mem_inter.mp hw₁).1).symm
      h13 h32
      ((F.mem_neighborFinset r₂ w₂).mp (Finset.mem_inter.mp hw₂).1)
      ((F.mem_neighborFinset v w₂).mp hw₂N).symm
  let Qpos := Q.filter fun r => (A r).Nonempty
  have hsum_eq : ∑ r ∈ Q, (A r).card = ∑ r ∈ Qpos, (A r).card := by
    dsimp only [Qpos]
    rw [← Finset.sum_filter_add_sum_filter_not Q (fun r => (A r).Nonempty)]
    have h0 : ∑ r ∈ Q.filter (fun r => ¬ (A r).Nonempty), (A r).card = 0 :=
      Finset.sum_eq_zero fun r hr => by
        rw [Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hr).2, Finset.card_empty]
    rw [h0, add_zero]
  rw [hsum_eq]
  by_cases hle1 : Qpos.card ≤ 1
  · rcases (by omega : Qpos.card = 0 ∨ Qpos.card = 1) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; omega
    · obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp h1
      have hr₀Q : r₀ ∈ Q := (Finset.mem_filter.mp (hr₀ ▸ Finset.mem_singleton_self r₀)).1
      rw [hr₀, Finset.sum_singleton]
      exact (hM r₀ hr₀Q).trans (le_max_right Q.card M)
  · have hcard1 : ∀ r ∈ Qpos, (A r).card ≤ 1 := by
      intro r₁ hr₁
      have hr₁Q : r₁ ∈ Q := (Finset.mem_filter.mp hr₁).1
      obtain ⟨r₂, hr₂⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hr₁]; omega : 0 < (Qpos.erase r₁).card)
      have hr21 : r₂ ≠ r₁ := (Finset.mem_erase.mp hr₂).1
      have hr₂_m := Finset.mem_filter.mp (Finset.mem_erase.mp hr₂).2
      obtain ⟨w₂, hw₂⟩ := hr₂_m.2
      rw [Finset.card_le_one]
      intro x hx y hy
      have hx2 := hno_cross r₁ hr₁Q r₂ hr₂_m.1 hr21.symm x hx w₂ hw₂
      have hy2 := hno_cross r₁ hr₁Q r₂ hr₂_m.1 hr21.symm y hy w₂ hw₂
      exact hx2.trans hy2.symm
    calc ∑ r ∈ Qpos, (A r).card ≤ ∑ _r ∈ Qpos, 1 := Finset.sum_le_sum hcard1
      _ = Qpos.card := by rw [Finset.sum_const_nat (fun _ _ => rfl), mul_one]
      _ ≤ Q.card := Finset.card_le_card (Finset.filter_subset _ Q)
      _ ≤ max Q.card M := le_max_left Q.card M

end LD7
