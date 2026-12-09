module

public import K4D12.L7Gen
public import K4D13.Wall1_D13

/-!
  `K4D12.Cell43`: **Proposition 3.1** of `PROOF_K4D12.md` (cell `|U| = 4`, `T = 3` at `Δ = 12`):
  a 7-set `K`, disjoint from `U`, carrying `≥ 16` edges of the strong clique `C`, forces
  `|C| ≤ |C avoiding U| + 28 + 12`. Native, Neon review pending.
-/

namespace K4D12

open SimpleGraph KGen KGLow

-- a `first | ...` alternative list below is shared across symmetric goals; silencing this linter keeps
-- lint logs (which embed the absolute source path) out of the .olean, so cold replay is byte-identical.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

@[expose] public section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every list of distinct vertices of a clique is a path. -/
lemma chain_of_clique {G : SimpleGraph V} {S : Finset V}
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b) :
    ∀ (L : List V), (∀ x ∈ L, x ∈ S) → L.Nodup → L.IsChain G.Adj
  | [], _, _ => List.IsChain.nil
  | [_], _, _ => List.isChain_singleton _
  | a :: b :: L, hL, hnd => by
    rw [List.isChain_cons_cons]
    refine ⟨hcl a (hL a (by simp)) b (hL b (by simp)) ?_, chain_of_clique hcl (b :: L)
      (fun x hx => hL x (List.mem_cons_of_mem _ hx)) hnd.of_cons⟩
    intro h; subst h; exact (List.nodup_cons.mp hnd).1 (by simp)

/-- `(F1)`: an outer `C`-edge `yz` and an inner `C`-edge `ab` are joined by a `G`-edge. -/
lemma cover_of_strong {G : SimpleGraph V} {C : Finset (Sym2 V)}
    (hC : CCKP43M.IsStrongCliqueSet G C) {K : Finset V} {y z a b : V}
    (hyz : s(y, z) ∈ C) (hy : y ∉ K) (hz : z ∉ K) (hab : s(a, b) ∈ C) (ha : a ∈ K) (hb : b ∈ K) :
    G.Adj y a ∨ G.Adj z a ∨ G.Adj y b ∨ G.Adj z b := by
  obtain ⟨p, q, hp, hq, hpq⟩ := hC.2 _ hab _ hyz
  rcases Sym2.mem_iff.mp hp with rfl | rfl <;> rcases Sym2.mem_iff.mp hq with rfl | rfl
  · rcases hpq with h | h
    · exact absurd (h ▸ ha) hy
    · exact Or.inl h.symm
  · rcases hpq with h | h
    · exact absurd (h ▸ ha) hz
    · exact Or.inr (Or.inl h.symm)
  · rcases hpq with h | h
    · exact absurd (h ▸ hb) hy
    · exact Or.inr (Or.inr (Or.inl h.symm))
  · rcases hpq with h | h
    · exact absurd (h ▸ hb) hz
    · exact Or.inr (Or.inr (Or.inr h.symm))

/-- `(F3)`: a 6-vertex path inside `K` closed through an outside edge `yz` is a `C₈`. -/
lemma c8_of_path6 {G : SimpleGraph V} (hC8 : IsC2kFree G 4) {K : Finset V} {P : List V}
    {b b' y z : V} (hlen : P.length = 6) (hnd : P.Nodup) (hch : P.IsChain G.Adj)
    (hhd : P.head? = some b) (hlast : P.getLast? = some b') (hPK : ∀ x ∈ P, x ∈ K)
    (hy : y ∉ K) (hz : z ∉ K) (hyz : G.Adj y z) (hyb : G.Adj y b) (hzb : G.Adj z b') : False := by
  obtain ⟨u, p, hp, hplen⟩ := KGen.CCKP43M.glue_path_cycle (G := G) P [z, y]
    (by simp [hlen]) hhd hlast hnd hch (List.cons_ne_nil _ _)
    (by simp [hyz.ne.symm]) (by simp [List.isChain_cons_cons]; exact hyz.symm)
    (fun q hq hqP => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact hz (hPK _ hqP)
      · exact hy (hPK _ hqP))
    (by simpa using hzb.symm) (by simpa using hyb)
  exact hC8 ⟨u, p, hp, by simp [hlen] at hplen; omega⟩

/-- `(F2)`: a Hamilton path of `K` whose ends are both adjacent to an outside `y` is a `C₈`. -/
lemma c8_of_path7 {G : SimpleGraph V} (hC8 : IsC2kFree G 4) {K : Finset V} {P : List V}
    {s t y : V} (hlen : P.length = 7) (hnd : P.Nodup) (hch : P.IsChain G.Adj)
    (hhd : P.head? = some s) (hlast : P.getLast? = some t) (hPK : ∀ x ∈ P, x ∈ K)
    (hy : y ∉ K) (hys : G.Adj y s) (hyt : G.Adj y t) : False := by
  obtain ⟨u, p, hp, hplen⟩ := KGen.CCKP43M.glue_path_cycle (G := G) P [y]
    (by simp [hlen]) hhd hlast hnd hch (List.cons_ne_nil _ _) (List.nodup_singleton y)
    (List.isChain_singleton y)
    (fun q hq hqP => by
      simp only [List.mem_singleton] at hq
      subst hq; exact hy (hPK _ hqP))
    (by simpa using hyt.symm) (by simpa using hys)
  exact hC8 ⟨u, p, hp, by simp [hlen] at hplen; omega⟩

lemma card_coe_finset (K : Finset V) : Fintype.card (K : Set V) = K.card :=
  (Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)).trans (Fintype.card_coe K)

/-- Paths of `G.induce K` are paths of `G` inside `K`. -/
lemma path_of_induce {G : SimpleGraph V} {K : Finset V} {P : List (K : Set V)} {a b : (K : Set V)}
    {n : ℕ} (hlen : P.length = n) (hnd : P.Nodup) (hch : P.IsChain (G.induce (K : Set V)).Adj)
    (hhd : P.head? = some a) (hlast : P.getLast? = some b) :
    (P.map Subtype.val).length = n ∧ (P.map Subtype.val).Nodup ∧
      (P.map Subtype.val).IsChain G.Adj ∧ (P.map Subtype.val).head? = some a.1 ∧
      (P.map Subtype.val).getLast? = some b.1 ∧ ∀ x ∈ P.map Subtype.val, x ∈ K := by
  refine ⟨by simp [hlen], hnd.map Subtype.val_injective, ?_, ?_, ?_, ?_⟩
  · rw [List.isChain_map]; exact hch.imp fun _ _ h => h
  · rw [List.head?_map, hhd]; rfl
  · rw [List.getLast?_map, hlast]; rfl
  · intro x hx
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
    exact z.2

/-- `|C_in(K)| ≤ |E(H[K])|` for any graph `H` containing the `C`-edges inside `K`. -/
lemma card_Cin_le_induce (H : SimpleGraph V) [DecidableRel H.Adj] (C : Finset (Sym2 V))
    (hCH : ∀ a b, s(a, b) ∈ C → H.Adj a b) (K : Finset V) :
    (C.filter fun e => ∀ v ∈ e, v ∈ K).card ≤ (H.induce (K : Set V)).edgeFinset.card := by
  have hsub : C.filter (fun e => ∀ v ∈ e, v ∈ K) ⊆
      (H.induce (K : Set V)).edgeFinset.image (Sym2.map Subtype.val) := by
    intro e he
    obtain ⟨heC, hall⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with
    | _ a b =>
      exact Finset.mem_image.mpr
        ⟨s(⟨a, hall a (Sym2.mem_mk_left a b)⟩, ⟨b, hall b (Sym2.mem_mk_right a b)⟩),
         ((H.induce (K : Set V)).mem_edgeFinset).mpr (hCH a b heC), rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

section Core

variable (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V))

/-- The strong-clique graph `H = (V, C)` with a decidable adjacency. -/
abbrev cG (hC : CCKP43M.IsStrongCliqueSet G C) : SimpleGraph V := edgeInducedGraph G C hC.1

instance cGDec (hC : CCKP43M.IsStrongCliqueSet G C) : DecidableRel (cG G C hC).Adj :=
  fun a b => inferInstanceAs (Decidable (s(a, b) ∈ C))

/-- **Non-pendant case:** if `G[K]` has minimum degree `≥ 2`, no `C`-edge avoids `K`... in the
sense that no `C`-edge `yz` with `y, z ∉ K` exists. -/
theorem no_outer_np (hC8 : IsC2kFree G 4) (hC : CCKP43M.IsStrongCliqueSet G C) {K : Finset V}
    (hK : K.card = 7) (hCK : 16 ≤ (C.filter fun e => ∀ v ∈ e, v ∈ K).card)
    (hNP : ∀ v : (K : Set V), ∃ x y : (K : Set V), x ≠ y ∧
      (G.induce (K : Set V)).Adj v x ∧ (G.induce (K : Set V)).Adj v y)
    {y z : V} (hyz : s(y, z) ∈ C) (hy : y ∉ K) (hz : z ∉ K) : False := by
  let J := G.induce (K : Set V)
  let H0 := (cG G C hC).induce (K : Set V)
  have hn : Fintype.card (K : Set V) = 7 := (card_coe_finset K).trans hK
  have hJE : 16 ≤ J.edgeFinset.card :=
    le_trans hCK (card_Cin_le_induce G C (fun a b h => hC.1 _ h) K)
  have hHE : 16 ≤ H0.edgeFinset.card :=
    le_trans hCK (card_Cin_le_induce (cG G C hC) C (fun a b h => h) K)
  have hyzG : G.Adj y z := hC.1 _ hyz
  let D : Finset (K : Set V) := Finset.univ.filter fun x => G.Adj y x.1 ∨ G.Adj z x.1
  have hD : 4 ≤ D.card := cover_ge_four H0 hn hHE D (fun a b hab => by
    rcases cover_of_strong hC hyz hy hz hab a.2 b.2 with h | h | h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩))
  -- the AH step for one outside vertex `w ∈ {y, z}` with `D ⊆ B_w`
  have hAH : ∀ w : V, w ∉ K → (∀ x ∈ D, G.Adj w x.1) → False := fun w hw hDw => by
    obtain ⟨s, hs, t, ht, hst, P, hlen, hnd, hch, hhd, hlast⟩ :=
      lemma7A_AH J hn hJE hNP D hD
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := path_of_induce hlen hnd hch hhd hlast
    exact c8_of_path7 hC8 h1 h2 h3 h4 h5 h6 hw (hDw s hs) (hDw t ht)
  by_cases hpair : ∃ b b' : (K : Set V), b ≠ b' ∧ G.Adj y b.1 ∧ G.Adj z b'.1
  · obtain ⟨b, b', hbb', hyb, hzb'⟩ := hpair
    have hb : ∃ x, x ≠ b' ∧ J.Adj b x := by
      obtain ⟨x1, x2, hx12, h1, h2⟩ := hNP b
      by_cases h : x1 = b'
      · exact ⟨x2, fun h' => hx12 (h.trans h'.symm), h2⟩
      · exact ⟨x1, h, h1⟩
    have hb' : ∃ x, x ≠ b ∧ J.Adj b' x := by
      obtain ⟨x1, x2, hx12, h1, h2⟩ := hNP b'
      by_cases h : x1 = b
      · exact ⟨x2, fun h' => hx12 (h.trans h'.symm), h2⟩
      · exact ⟨x1, h, h1⟩
    obtain ⟨P, hlen, hnd, hch, hhd, hlast⟩ := lemma7A_P6 J hn hJE hbb' hb hb'
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := path_of_induce hlen hnd hch hhd hlast
    exact c8_of_path6 hC8 h1 h2 h3 h4 h5 h6 hy hz hyzG hyb hzb'
  · push Not at hpair
    by_cases hzne : ∃ b' : (K : Set V), G.Adj z b'.1
    · obtain ⟨b', hb'⟩ := hzne
      refine hAH z hz fun x hx => ?_
      rcases (Finset.mem_filter.mp hx).2 with h | h
      · by_cases hxb : x = b'
        · rw [hxb]; exact hb'
        · exact absurd hb' (hpair x b' hxb h)
      · exact h
    · push Not at hzne
      refine hAH y hy fun x hx => ?_
      rcases (Finset.mem_filter.mp hx).2 with h | h
      · exact h
      · exact absurd h (hzne x)

end Core

/-- A 6-vertex path through a 6-clique `K'` between two prescribed distinct vertices. -/
lemma path6_in_clique {G : SimpleGraph V} {K' : Finset V} (hK' : K'.card = 6)
    (hcl : ∀ a ∈ K', ∀ b ∈ K', a ≠ b → G.Adj a b) {x x' : V} (hx : x ∈ K') (hx' : x' ∈ K')
    (hxx : x ≠ x') :
    ∃ P : List V, P.length = 6 ∧ P.Nodup ∧ P.IsChain G.Adj ∧ P.head? = some x ∧
      P.getLast? = some x' ∧ ∀ v ∈ P, v ∈ K' := by
  let R := (K'.erase x).erase x'
  have hx'R : x' ∉ R := Finset.notMem_erase x' _
  have hxR : x ∉ R := fun h => Finset.notMem_erase x _ (Finset.mem_of_mem_erase h)
  have hR : R.card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hxx, hx'⟩),
      Finset.card_erase_of_mem hx, hK']
  have hRK : ∀ v ∈ R, v ∈ K' := fun v hv => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)
  let P := x :: (R.toList ++ [x'])
  have hmem : ∀ v ∈ P, v ∈ K' := by
    intro v hv
    simp only [P, List.mem_cons, List.mem_append, Finset.mem_toList, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | hv | rfl
    · exact hx
    · exact hRK v hv
    · exact hx'
  have hnd : P.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · simp only [List.mem_append, Finset.mem_toList, List.mem_singleton, not_or]
      exact ⟨hxR, hxx⟩
    · refine List.nodup_append.mpr ⟨R.nodup_toList, List.nodup_singleton _, ?_⟩
      intro a ha b hb hab
      simp only [List.mem_singleton] at hb
      subst hb; subst hab
      exact hx'R (Finset.mem_toList.mp ha)
  refine ⟨P, ?_, hnd, chain_of_clique hcl P hmem hnd, rfl, ?_, hmem⟩
  · simp [P, hR]
  · show (x :: (R.toList ++ [x'])).getLast? = some x'
    rw [← List.cons_append]; exact List.getLast?_concat

/-- `C`-edges inside a 6-set `K'` all present: an outer `C`-edge `yz` has one "big" end
(`≥ 5` neighbours in `K'`); otherwise a `C₈` appears. -/
theorem outer_big (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V))
    (hC8 : IsC2kFree G 4) (hC : CCKP43M.IsStrongCliqueSet G C) {K' : Finset V}
    (hK' : K'.card = 6) (hcl : ∀ a ∈ K', ∀ b ∈ K', a ≠ b → s(a, b) ∈ C)
    {y z : V} (hyz : s(y, z) ∈ C) (hy : y ∉ K') (hz : z ∉ K') :
    5 ≤ (K'.filter (G.Adj y)).card ∨ 5 ≤ (K'.filter (G.Adj z)).card := by
  have hclG : ∀ a ∈ K', ∀ b ∈ K', a ≠ b → G.Adj a b := fun a ha b hb hab => hC.1 _ (hcl a ha b hb hab)
  have hyzG : G.Adj y z := hC.1 _ hyz
  let By := K'.filter (G.Adj y)
  let Bz := K'.filter (G.Adj z)
  have hU5 : 5 ≤ (By ∪ Bz).card := by
    by_contra hlt
    have hsub : By ∪ Bz ⊆ K' := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have h2 : 1 < (K' \ (By ∪ Bz)).card := by
      have := Finset.card_sdiff_add_card_eq_card hsub; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
    obtain ⟨haK, haB⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hbK, hbB⟩ := Finset.mem_sdiff.mp hb
    rcases cover_of_strong hC hyz hy hz (hcl a haK b hbK hab) haK hbK with h | h | h | h
    · exact haB (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haK, h⟩))
    · exact haB (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haK, h⟩))
    · exact hbB (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbK, h⟩))
    · exact hbB (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbK, h⟩))
  have hnopair : ∀ x ∈ By, ∀ x' ∈ Bz, x = x' := by
    intro x hx x' hx'
    by_contra hxx
    obtain ⟨hxK, hyx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx'K, hzx'⟩ := Finset.mem_filter.mp hx'
    obtain ⟨P, h1, h2, h3, h4, h5, h6⟩ := path6_in_clique hK' hclG hxK hx'K hxx
    exact c8_of_path6 hC8 h1 h2 h3 h4 h5 h6 hy hz hyzG hyx hzx'
  by_cases hzne : Bz.Nonempty
  · obtain ⟨b', hb'⟩ := hzne
    right
    have hsub : By ∪ Bz ⊆ Bz := Finset.union_subset (fun x hx => (hnopair x hx b' hb') ▸ hb')
      Finset.Subset.rfl
    exact le_trans hU5 (Finset.card_le_card hsub)
  · left
    have hz0 : Bz = ∅ := Finset.not_nonempty_iff_eq_empty.mp hzne
    have : By ∪ Bz = By := by rw [hz0, Finset.union_empty]
    rw [this] at hU5; exact hU5

/-- **TwoBig:** two distinct outside vertices each with `≥ 5` neighbours in a 6-clique give a `C₈`. -/
theorem two_big (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) {K' : Finset V}
    (hK' : K'.card = 6) (hcl : ∀ a ∈ K', ∀ b ∈ K', a ≠ b → G.Adj a b)
    {y1 y2 : V} (hy12 : y1 ≠ y2) (hy1 : y1 ∉ K') (hy2 : y2 ∉ K')
    (h1 : 5 ≤ (K'.filter (G.Adj y1)).card) (h2 : 5 ≤ (K'.filter (G.Adj y2)).card) : False := by
  obtain ⟨x3, hx3, x4, hx4, hx34⟩ := Finset.one_lt_card.mp (by omega : 1 < (K'.filter (G.Adj y2)).card)
  obtain ⟨hx3K, hy2x3⟩ := Finset.mem_filter.mp hx3
  obtain ⟨hx4K, hy2x4⟩ := Finset.mem_filter.mp hx4
  have hB1 : 1 < ((K'.filter (G.Adj y1)) \ {x3, x4}).card := by
    have := Finset.le_card_sdiff ({x3, x4} : Finset V) (K'.filter (G.Adj y1))
    have hc : ({x3, x4} : Finset V).card = 2 := Finset.card_pair hx34
    omega
  obtain ⟨x1, hx1, x6, hx6, hx16⟩ := Finset.one_lt_card.mp hB1
  obtain ⟨hx1F, hx1n⟩ := Finset.mem_sdiff.mp hx1
  obtain ⟨hx6F, hx6n⟩ := Finset.mem_sdiff.mp hx6
  obtain ⟨hx1K, hy1x1⟩ := Finset.mem_filter.mp hx1F
  obtain ⟨hx6K, hy1x6⟩ := Finset.mem_filter.mp hx6F
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx1n hx6n
  let Q4 : Finset V := {x1, x3, x4, x6}
  have hQ4 : Q4.card = 4 := by
    simp only [Q4]
    rw [Finset.card_insert_of_notMem (by simp [hx1n.1, hx1n.2, hx16]),
      Finset.card_insert_of_notMem (by simp [hx34, Ne.symm hx6n.1]),
      Finset.card_pair (Ne.symm hx6n.2)]
  have hQK : Q4 ⊆ K' := by
    intro v hv; simp only [Q4, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have hR2 : (K' \ Q4).card = 2 := by
    have := Finset.card_sdiff_add_card_eq_card hQK; omega
  obtain ⟨x2, x5, hx25, hR⟩ := Finset.card_eq_two.mp hR2
  have hx2 : x2 ∈ K' \ Q4 := by rw [hR]; simp
  have hx5 : x5 ∈ K' \ Q4 := by rw [hR]; simp
  obtain ⟨hx2K, hx2Q⟩ := Finset.mem_sdiff.mp hx2
  obtain ⟨hx5K, hx5Q⟩ := Finset.mem_sdiff.mp hx5
  simp only [Q4, Finset.mem_insert, Finset.mem_singleton, not_or] at hx2Q hx5Q
  have hnK : ∀ v ∈ K', v ≠ y1 ∧ v ≠ y2 := fun v hv =>
    ⟨fun h => hy1 (h ▸ hv), fun h => hy2 (h ▸ hv)⟩
  obtain ⟨n1a, n1b⟩ := hnK x1 hx1K
  obtain ⟨n2a, n2b⟩ := hnK x2 hx2K
  obtain ⟨n3a, n3b⟩ := hnK x3 hx3K
  obtain ⟨n4a, n4b⟩ := hnK x4 hx4K
  obtain ⟨n5a, n5b⟩ := hnK x5 hx5K
  obtain ⟨n6a, n6b⟩ := hnK x6 hx6K
  have a12 := hcl x1 hx1K x2 hx2K (Ne.symm hx2Q.1)
  have a23 := hcl x2 hx2K x3 hx3K hx2Q.2.1
  have a45 := hcl x4 hx4K x5 hx5K (Ne.symm hx5Q.2.2.1)
  have a56 := hcl x5 hx5K x6 hx6K hx5Q.2.2.2
  let P := [y1, x1, x2, x3]
  let Q := [y2, x4, x5, x6]
  obtain ⟨u, p, hp, hplen⟩ := KGen.CCKP43M.glue_path_cycle (G := G) (x := y1) (r := x3) P Q
    (by simp [P, Q]) rfl rfl
    (by simp [P, List.nodup_cons, n1a.symm, n2a.symm, n3a.symm, Ne.symm hx2Q.1, hx1n.1,
      hx2Q.2.1])
    (by simp [P, List.isChain_cons_cons]; exact ⟨hy1x1, a12, a23⟩) (List.cons_ne_nil _ _)
    (by simp [Q, List.nodup_cons, n4b.symm, n5b.symm, n6b.symm, Ne.symm hx5Q.2.2.1,
      Ne.symm hx6n.2, hx5Q.2.2.2])
    (by simp [Q, List.isChain_cons_cons]; exact ⟨hy2x4, a45, a56⟩)
    (by
      intro q hq hqP
      simp only [Q, P, List.mem_cons, List.not_mem_nil, or_false] at hq hqP
      rcases hq with rfl | rfl | rfl | rfl <;> rcases hqP with h | h | h | h <;>
        first
        | exact hy12 h.symm | exact n4a h | exact n5a h | exact n6a h
        | exact n1b h.symm | exact n2b h.symm | exact n3b h.symm
        | exact hx1n.2 h.symm | exact hx2Q.2.2.1 h.symm | exact hx34 h.symm
        | exact hx2Q.2.2.2 h.symm | exact hx5Q.1 h | exact hx5Q.2.1 h | exact hx6n.1 h
        | exact hx16 h.symm | exact hx2Q.1 h.symm | exact hx6n.2 h | exact hx5Q.2.2.1 h
        | exact hx2Q.2.2.2 h | exact hx34 h | exact n1a h | exact n2a h | exact n3a h
        | exact n4b h.symm | exact n5b h.symm | exact n6b h.symm | exact hx16 h | exact hx25 h
        | exact hx25 h.symm | exact hx2Q.2.1 h | exact hx2Q.2.1 h.symm | exact hx5Q.2.1 h.symm
        | exact hx5Q.1 h.symm | exact hx1n.1 h | exact hx1n.1 h.symm | exact hx6n.1 h.symm
        | exact hx1n.2 h | exact hx6n.2 h.symm)
    (by simpa [Q] using hy2x3.symm) (by simpa [Q] using hy1x6.symm)
  exact hC8 ⟨u, p, hp, by simp [P, Q] at hplen; omega⟩

lemma card_filter_mem_le_degree (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V))
    (hC : ∀ e ∈ C, e ∈ G.edgeSet) (β : V) : (C.filter fun e => β ∈ e).card ≤ G.degree β := by
  have hsub : C.filter (fun e => β ∈ e) ⊆ (G.neighborFinset β).image (fun w => s(β, w)) := by
    intro e he
    obtain ⟨heC, hβ⟩ := Finset.mem_filter.mp he
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hβ
    exact Finset.mem_image.mpr ⟨w, (G.mem_neighborFinset β w).mpr (hC _ heC), rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
    (by rw [G.card_neighborFinset_eq_degree]))

/-- **Proposition 3.1 (cell `|U| = 4, T = 3`, core count).** If a 7-set `K` disjoint from `U`
carries `≥ 16` edges of the strong clique `C` in a `C₈`-free graph of maximum degree `≤ 12`, then
`|C| ≤ |C avoiding U| + 28 + 12`. -/
theorem cell43_bound (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ x, G.degree x ≤ 12)
    (U K : Finset V) (hU : U.card = 4) (hK : K.card = 7) (hKU : Disjoint K U)
    (hCK : 16 ≤ (C.filter fun e => ∀ v ∈ e, v ∈ K).card) :
    C.card ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card + 40 := by
  let CU := C.filter fun e => ∃ v ∈ e, v ∈ U
  have hpart : CU.card + (C.filter fun e => ∀ v ∈ e, v ∉ U).card = C.card := by
    have hneg : C.filter (fun e => ¬ ∃ v ∈ e, v ∈ U) = C.filter fun e => ∀ v ∈ e, v ∉ U := by
      ext e; simp
    rw [← hneg]; exact Finset.card_filter_add_card_filter_not (s := C) (p := fun e => ∃ v ∈ e, v ∈ U)
  let CUK := CU.filter fun e => ∃ v ∈ e, v ∈ K
  let Cout := CU.filter fun e => ∀ v ∈ e, v ∉ K
  have hpart2 : CUK.card + Cout.card = CU.card := by
    have hneg : CU.filter (fun e => ¬ ∃ v ∈ e, v ∈ K) = Cout := by ext e; simp [Cout]
    rw [← hneg]; exact Finset.card_filter_add_card_filter_not (s := CU) (p := fun e => ∃ v ∈ e, v ∈ K)
  -- `|C_{UK}| ≤ 28`
  have hUK : CUK.card ≤ 28 := by
    have hsub : CUK ⊆ (U ×ˢ K).image (fun p => s(p.1, p.2)) := by
      intro e he
      obtain ⟨he1, ⟨k, hk, hkK⟩⟩ := Finset.mem_filter.mp he
      obtain ⟨_, ⟨u, hu, huU⟩⟩ := Finset.mem_filter.mp he1
      have hne : u ≠ k := fun h => Finset.disjoint_left.mp hKU hkK (h ▸ huU)
      have heq : e = s(u, k) := (Sym2.mem_and_mem_iff hne).mp ⟨hu, hk⟩
      exact Finset.mem_image.mpr ⟨(u, k), Finset.mem_product.mpr ⟨huU, hkK⟩, heq.symm⟩
    calc CUK.card ≤ ((U ×ˢ K).image (fun p => s(p.1, p.2))).card := Finset.card_le_card hsub
      _ ≤ (U ×ˢ K).card := Finset.card_image_le
      _ = 28 := by rw [Finset.card_product, hU, hK]
  -- every outer edge is `s(y, z)` with `y, z ∉ K`
  have hout : ∀ e ∈ Cout, ∃ y z, e = s(y, z) ∧ s(y, z) ∈ C ∧ y ∉ K ∧ z ∉ K := by
    intro e he
    obtain ⟨he1, hall⟩ := Finset.mem_filter.mp he
    have heC := (Finset.mem_filter.mp he1).1
    induction e using Sym2.ind with
    | _ y z => exact ⟨y, z, rfl, heC, hall y (Sym2.mem_mk_left y z), hall z (Sym2.mem_mk_right y z)⟩
  have hout12 : Cout.card ≤ 12 := by
    let J := G.induce (K : Set V)
    by_cases hNP : ∀ v : (K : Set V), ∃ x y : (K : Set V), x ≠ y ∧ J.Adj v x ∧ J.Adj v y
    · have h0 : Cout = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by
        obtain ⟨y, z, -, hyz, hy, hz⟩ := hout e he
        exact no_outer_np G C hC8 hC hK hCK hNP hyz hy hz
      rw [h0, Finset.card_empty]; omega
    · push Not at hNP
      obtain ⟨v, hv⟩ := hNP
      let H0 := (cG G C hC).induce (K : Set V)
      have hn : Fintype.card (K : Set V) = 7 := (card_coe_finset K).trans hK
      have hHE : 16 ≤ H0.edgeFinset.card :=
        le_trans hCK (card_Cin_le_induce (cG G C hC) C (fun a b h => h) K)
      have hvH : ∀ x y, x ≠ y → H0.Adj v x → ¬ H0.Adj v y := fun x y hxy hx hy =>
        hv x y hxy (hC.1 _ hx) (hC.1 _ hy)
      have hpc := pend_clique H0 hn hHE v hvH
      let K' := K.erase v.1
      have hK' : K'.card = 6 := by rw [Finset.card_erase_of_mem v.2, hK]
      have hcl : ∀ a ∈ K', ∀ b ∈ K', a ≠ b → s(a, b) ∈ C := by
        intro a ha b hb hab
        obtain ⟨hav, haK⟩ := Finset.mem_erase.mp ha
        obtain ⟨hbv, hbK⟩ := Finset.mem_erase.mp hb
        exact hpc ⟨a, haK⟩ ⟨b, hbK⟩ (fun h => hav (congrArg Subtype.val h))
          (fun h => hbv (congrArg Subtype.val h)) (fun h => hab (congrArg Subtype.val h))
      have hclG : ∀ a ∈ K', ∀ b ∈ K', a ≠ b → G.Adj a b := fun a ha b hb hab =>
        hC.1 _ (hcl a ha b hb hab)
      have hnK' : ∀ w, w ∉ K → w ∉ K' := fun w hw h => hw (Finset.mem_of_mem_erase h)
      by_cases hβ : ∃ β, β ∉ K' ∧ 5 ≤ (K'.filter (G.Adj β)).card
      · obtain ⟨β, hβK, hβ5⟩ := hβ
        have hsub : Cout ⊆ C.filter fun e => β ∈ e := by
          intro e he
          obtain ⟨y, z, rfl, hyz, hy, hz⟩ := hout e he
          refine Finset.mem_filter.mpr ⟨hyz, ?_⟩
          rcases outer_big G C hC8 hC hK' hcl hyz (hnK' y hy) (hnK' z hz) with h | h
          · by_cases hyβ : y = β
            · rw [hyβ]; exact Sym2.mem_mk_left _ _
            · exact absurd (two_big G hC8 hK' hclG hyβ (hnK' y hy) hβK h hβ5) id
          · by_cases hzβ : z = β
            · rw [hzβ]; exact Sym2.mem_mk_right _ _
            · exact absurd (two_big G hC8 hK' hclG hzβ (hnK' z hz) hβK h hβ5) id
        exact (Finset.card_le_card hsub).trans
          ((card_filter_mem_le_degree G C hC.1 β).trans (hdeg β))
      · push Not at hβ
        have h0 : Cout = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by
          obtain ⟨y, z, -, hyz, hy, hz⟩ := hout e he
          rcases outer_big G C hC8 hC hK' hcl hyz (hnK' y hy) (hnK' z hz) with h | h
          · exact absurd h (Nat.not_le.mpr (hβ y (hnK' y hy)))
          · exact absurd h (Nat.not_le.mpr (hβ z (hnK' z hz)))
        rw [h0, Finset.card_empty]; omega
  omega

end
end K4D12
