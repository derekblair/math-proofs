module

public import K4D11.QClose
public import KGen.UnifiedAccounting

/-!
  `K4D11.LemmaQ`: **Lemma Q** (`PROOF_K4D11.md` §9). Let `Q` be a 5-set disjoint from `U` carrying
  `≥ 8` edges of the strong clique `C`, and let `x — y — z` be a `G`-path in `U` with `x ≠ z` and
  `n_x, n_z ≥ 3` (`n_v = |extNbrs C U v|`). Then `G` contains a `C₈`.

  Proof: with `A v = Q ∩ N(v)` and `W v = extNbrs C U v \ Q`, if `|A x| ≥ 3` (or `|A z| ≥ 3`)
  close through a Hamilton path or a 4-vertex path of `Q` (`lq_bigx`); otherwise `W x, W z ≠ ∅`,
  every `a ∈ W x` has `A a ≠ ∅` by the cover, and the outside path `c z y x a` (or `z y x a`)
  closes with a 3- or 4-vertex `Q`-path. Native, Neon review pending.
-/

namespace K4D11

open SimpleGraph KGen KGLow K4D12

-- keep lint logs (which embed the absolute source path) out of the .olean, so cold replay is byte-identical
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

@[expose] public section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma nodup3_of {α : Type*} {a b c : α} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    [a, b, c].Nodup := by simp [h1, h2, h3]

lemma nodup4_of {α : Type*} {a b c d : α} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c)
    (h5 : b ≠ d) (h6 : c ≠ d) : [a, b, c, d].Nodup := by simp [h1, h2, h3, h4, h5, h6]

lemma nodup5_of {α : Type*} {a b c d e : α} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : a ≠ e)
    (h5 : b ≠ c) (h6 : b ≠ d) (h7 : b ≠ e) (h8 : c ≠ d) (h9 : c ≠ e) (h10 : d ≠ e) :
    [a, b, c, d, e].Nodup := by simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

lemma neU {U : Finset V} {a b : V} (ha : a ∉ U) (hb : b ∈ U) : a ≠ b := by
  rintro rfl; exact ha hb

/-- `W v`: the `C`-neighbours of `v` outside `U ∪ Q`. -/
abbrev WQ (C : Finset (Sym2 V)) (U Q : Finset V) (v : V) : Finset V :=
  (extNbrs C U v).filter (· ∉ Q)

lemma memWQ {C : Finset (Sym2 V)} {U Q : Finset V} {v a : V} (h : a ∈ WQ C U Q v) :
    a ∉ Q ∧ a ∉ U ∧ s(v, a) ∈ C := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
  exact ⟨h2, (Finset.mem_filter.mp h1).2.1, (Finset.mem_filter.mp h1).2.2⟩

/-- `n_v ≤ |A v| + |W v|`. -/
lemma n_le_AW {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset (Sym2 V)}
    (hC : CCKP43M.IsStrongCliqueSet G C) (U Q : Finset V) (v : V) :
    (extNbrs C U v).card ≤ (AQ G Q v).card + (WQ C U Q v).card := by
  have hsplit : ((extNbrs C U v).filter (· ∈ Q)).card + (WQ C U Q v).card =
      (extNbrs C U v).card :=
    Finset.card_filter_add_card_filter_not (s := extNbrs C U v) (fun w => w ∈ Q)
  have hsub : (extNbrs C U v).filter (· ∈ Q) ⊆ AQ G Q v := by
    intro w hw
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨h2, hC.1 _ (Finset.mem_filter.mp h1).2.2⟩
  have := Finset.card_le_card hsub
  omega

lemma exists_ne_of_cover {S T : Finset V} (h : 3 ≤ (S ∪ T).card) {p : V} (hT : T ⊆ {p}) :
    ∃ p' ∈ S, p' ≠ p := by
  by_contra hno
  push Not at hno
  have : S ∪ T ⊆ {p} := Finset.union_subset (fun q hq => Finset.mem_singleton.mpr (hno q hq)) hT
  have := Finset.card_le_card this
  rw [Finset.card_singleton] at this
  omega

variable {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset (Sym2 V)}

/-- The `|A x| ≥ 3` case: close with `x y z` (Hamilton path of `Q`) or `c z y x` (4-path). -/
theorem lq_bigx (hC8 : IsC2kFree G 4) (hC : CCKP43M.IsStrongCliqueSet G C) {U Q : Finset V}
    (hQ : Q.card = 5) (hQU : Disjoint Q U) (hCQ : 8 ≤ CinQ C Q) {x y z : V} (hx : x ∈ U)
    (hy : y ∈ U) (hz : z ∈ U) (hxz : x ≠ z) (hxy : G.Adj x y) (hyz : G.Adj y z)
    (hAx : 3 ≤ (AQ G Q x).card) (hnz : 1 ≤ (extNbrs C U z).card) : False := by
  have hxQ : x ∉ Q := Finset.disjoint_right.mp hQU hx
  have hyQ : y ∉ Q := Finset.disjoint_right.mp hQU hy
  have hzQ : z ∉ Q := Finset.disjoint_right.mp hQU hz
  rcases (AQ G Q z).eq_empty_or_nonempty with hAz | ⟨p, hp⟩
  · have hW := n_le_AW hC U Q z
    rw [hAz, Finset.card_empty] at hW
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (WQ C U Q z).card)
    obtain ⟨hcQ, hcU, hzc⟩ := memWQ hc
    have hcov := cover3 hC hQ hCQ hzc hzQ hcQ
    rw [hAz, Finset.empty_union] at hcov
    obtain ⟨p', hp'⟩ := Finset.card_pos.mp (by omega : 0 < (AQ G Q c).card)
    obtain ⟨p, hp, hpp⟩ := Finset.exists_mem_ne (by omega : 1 < (AQ G Q x).card) p'
    exact close4 hC8 hC hQ hCQ (o1 := c) (o2 := z) (o3 := y) (o4 := x)
      (nodup4_of (neU hcU hz) (neU hcU hy) (neU hcU hx) hyz.ne.symm hxz.symm hxy.ne.symm)
      (hC.1 _ hzc).symm hyz.symm hxy.symm (by simp [hcQ, hzQ, hyQ, hxQ]) hp hp' hpp
  · exact close3 hC8 hC hQ hCQ (o1 := x) (o2 := y) (o3 := z)
      (nodup3_of hxy.ne hxz hyz.ne) hxy hyz (by simp [hxQ, hyQ, hzQ]) hp hAx

/-- **Lemma Q.** -/
theorem lemmaQ (hC8 : IsC2kFree G 4) (hC : CCKP43M.IsStrongCliqueSet G C) {U Q : Finset V}
    (hQ : Q.card = 5) (hQU : Disjoint Q U) (hCQ : 8 ≤ CinQ C Q) {x y z : V} (hx : x ∈ U)
    (hy : y ∈ U) (hz : z ∈ U) (hxz : x ≠ z) (hxy : G.Adj x y) (hyz : G.Adj y z)
    (hnx : 3 ≤ (extNbrs C U x).card) (hnz : 3 ≤ (extNbrs C U z).card) : False := by
  have hxQ : x ∉ Q := Finset.disjoint_right.mp hQU hx
  have hyQ : y ∉ Q := Finset.disjoint_right.mp hQU hy
  have hzQ : z ∉ Q := Finset.disjoint_right.mp hQU hz
  by_cases hAx : 3 ≤ (AQ G Q x).card
  · exact lq_bigx hC8 hC hQ hQU hCQ hx hy hz hxz hxy hyz hAx (by omega)
  by_cases hAz : 3 ≤ (AQ G Q z).card
  · exact lq_bigx hC8 hC hQ hQU hCQ hz hy hx hxz.symm hyz.symm hxy.symm hAz (by omega)
  push Not at hAx hAz
  -- every outside `C`-neighbour `a` of `x` (resp. `z`) has `A a ≠ ∅`
  have hAa : ∀ {v a : V}, v ∈ U → (AQ G Q v).card < 3 → a ∈ WQ C U Q v → (AQ G Q a).Nonempty := by
    intro v a hv hAv ha
    obtain ⟨haQ, -, hva⟩ := memWQ ha
    have hcov := cover3 hC hQ hCQ hva (Finset.disjoint_right.mp hQU hv) haQ
    have := Finset.card_union_le (AQ G Q v) (AQ G Q a)
    exact Finset.card_pos.mp (by omega)
  by_cases hpair : ∃ a ∈ WQ C U Q x, ∃ c ∈ WQ C U Q z, a ≠ c
  · obtain ⟨a, ha, c, hc, hac⟩ := hpair
    obtain ⟨haQ, haU, hxa⟩ := memWQ ha
    obtain ⟨hcQ, hcU, hzc⟩ := memWQ hc
    obtain ⟨p, hp⟩ := hAa hx hAx ha
    by_cases hp' : ∃ p' ∈ AQ G Q c, p' ≠ p
    · obtain ⟨p', hp', hpp⟩ := hp'
      exact close5 hC8 hC hQ hCQ (o1 := c) (o2 := z) (o3 := y) (o4 := x) (o5 := a)
        (nodup5_of (neU hcU hz) (neU hcU hy) (neU hcU hx) (Ne.symm hac) hyz.ne.symm hxz.symm
          (Ne.symm (neU haU hz)) hxy.ne.symm (Ne.symm (neU haU hy)) (Ne.symm (neU haU hx)))
        (hC.1 _ hzc).symm hyz.symm hxy.symm (hC.1 _ hxa) (by simp [hcQ, hzQ, hyQ, hxQ, haQ])
        hp hp' (Ne.symm hpp)
    · push Not at hp'
      have hsub : AQ G Q c ⊆ {p} := fun q hq => Finset.mem_singleton.mpr (hp' q hq)
      obtain ⟨p', hp'z, hpp⟩ := exists_ne_of_cover (cover3 hC hQ hCQ hzc hzQ hcQ) hsub
      exact close4 hC8 hC hQ hCQ (o1 := z) (o2 := y) (o3 := x) (o4 := a)
        (nodup4_of hyz.ne.symm hxz.symm (Ne.symm (neU haU hz)) hxy.ne.symm (Ne.symm (neU haU hy))
          (Ne.symm (neU haU hx)))
        hyz.symm hxy.symm (hC.1 _ hxa) (by simp [hzQ, hyQ, hxQ, haQ]) hp hp'z (Ne.symm hpp)
  · push Not at hpair
    have hWx := n_le_AW hC U Q x
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (WQ C U Q x).card)
    obtain ⟨haQ, haU, hxa⟩ := memWQ ha
    have hWz1 : (WQ C U Q z).card ≤ 1 := Finset.card_le_one.mpr fun c1 h1 c2 h2 =>
      (hpair a ha c1 h1).symm.trans (hpair a ha c2 h2)
    have hWz := n_le_AW hC U Q z
    obtain ⟨p, hp⟩ := hAa hx hAx ha
    obtain ⟨p', hp'z, hpp⟩ := Finset.exists_mem_ne (by omega : 1 < (AQ G Q z).card) p
    exact close4 hC8 hC hQ hCQ (o1 := z) (o2 := y) (o3 := x) (o4 := a)
      (nodup4_of hyz.ne.symm hxz.symm (Ne.symm (neU haU hz)) hxy.ne.symm (Ne.symm (neU haU hy))
        (Ne.symm (neU haU hx)))
      hyz.symm hxy.symm (hC.1 _ hxa) (by simp [hzQ, hyQ, hxQ, haQ]) hp hp'z (Ne.symm hpp)

end
end K4D11
