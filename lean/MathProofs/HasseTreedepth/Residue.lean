import MathProofs.HasseTreedepth.StalkLevels
import MathProofs.HasseTreedepth.Petals

/-!
# The residue of the extension count

`extCount_residue`: for a prime `p` above `s` and the number of petals, and `|V| = r s`,

  `e(P'(p)) ≡ A_p · M (mod p)`,

where `A_p = residueFactor` is a product of factorials below `p` (`residueFactor_coprime`) and
`M = petalSum` sums, over balanced proper colorings `k`, the extensions of the petals left over
by `k`. The proof walks the anchor gaps: the color gaps (`color_step`, iterated in
`color_induction`) place `s` lowers per color, the vertex and edge gaps (`vertex_edge_step`)
force one upper per vertex and one pair per edge, and the placements that survive modulo `p`
are exactly the balanced proper colorings (`good_compat_iff`).
-/

universe u v

namespace HasseTreedepth

open Elem Finset

section Good

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {r p s : ℕ}

/-- Placed lowers after the first `i` color gaps: exactly `s` lowers of each level below `i`. -/
def Good (i : ℕ) : Finset (Finset (Elem V E r p s)) :=
  (univ.filter (fun x : Elem V E r p s => ∃ w, ∃ j : Fin r, x = lower w j ∧ (j : ℕ) < i)
    ).powerset.filter (fun Pl => ∀ j : Fin r, (j : ℕ) < i →
      (univ.filter (fun w => (lower w j : Elem V E r p s) ∈ Pl)).card = s)

theorem mem_Good {i : ℕ} {Pl : Finset (Elem V E r p s)} :
    Pl ∈ Good i ↔ (∀ x ∈ Pl, ∃ w, ∃ j : Fin r, x = lower w j ∧ (j : ℕ) < i) ∧
      ∀ j : Fin r, (j : ℕ) < i →
        (univ.filter (fun w => (lower w j : Elem V E r p s) ∈ Pl)).card = s := by
  simp only [Good, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, Finset.mem_univ,
    true_and]

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem lower_mem_lowerSet {U : Finset V} {w : V} {i j : Fin r} :
    (lower w j : Elem V E r p s) ∈ lowerSet U i ↔ w ∈ U ∧ j = i := by
  rw [mem_lowerSet]
  constructor
  · rintro ⟨w', hw', h⟩
    obtain ⟨rfl, rfl⟩ := Elem.lower.inj h
    exact ⟨hw', rfl⟩
  · rintro ⟨hw, rfl⟩
    exact ⟨w, hw, rfl⟩

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem lower_mem_lowerSetK {k : V → Fin r} {w : V} {j : Fin r} :
    (lower w j : Elem V E r p s) ∈ lowerSetK k ↔ k w = j := by
  rw [mem_lowerSetK]
  constructor
  · rintro ⟨w', h⟩
    obtain ⟨rfl, rfl⟩ := Elem.lower.inj h
    rfl
  · rintro rfl
    exact ⟨w, rfl⟩

theorem Good_zero : (Good 0 : Finset (Finset (Elem V E r p s))) = {∅} := by
  ext Pl
  rw [mem_Good, Finset.mem_singleton]
  constructor
  · rintro ⟨h, -⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨w, j, -, hj⟩ := h x hx
    omega
  · rintro rfl
    exact ⟨fun x hx => absurd hx (Finset.notMem_empty x), fun j hj => absurd hj (by omega)⟩

theorem lowers_of_mem_Good {i : ℕ} {Pl : Finset (Elem V E r p s)} (h : Pl ∈ Good i) :
    ∀ x ∈ Pl, ∃ w, ∃ j : Fin r, x = lower w j := by
  intro x hx
  obtain ⟨w, j, rfl, -⟩ := (mem_Good.1 h).1 x hx
  exact ⟨w, j, rfl⟩

theorem not_lower_mem_Good {i : Fin r} {Pl : Finset (Elem V E r p s)} (h : Pl ∈ Good i)
    (w : V) : (lower w i : Elem V E r p s) ∉ Pl := by
  intro hx
  obtain ⟨w', j, h', hj⟩ := (mem_Good.1 h).1 _ hx
  obtain ⟨-, rfl⟩ := Elem.lower.inj h'
  exact lt_irrefl _ hj

theorem union_mem_Good {i : Fin r} {Pl : Finset (Elem V E r p s)} (hPl : Pl ∈ Good i)
    {U : Finset V} (hU : U ∈ powersetCard s univ) : Pl ∪ lowerSet U i ∈ Good ((i : ℕ) + 1) := by
  have hUs := (Finset.mem_powersetCard.1 hU).2
  obtain ⟨h1, h2⟩ := mem_Good.1 hPl
  refine mem_Good.2 ⟨fun x hx => ?_, fun j hj => ?_⟩
  · rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨w, j, rfl, hj⟩ := h1 x hx
      exact ⟨w, j, rfl, by omega⟩
    · obtain ⟨w, -, rfl⟩ := mem_lowerSet.1 hx
      exact ⟨w, i, rfl, by omega⟩
  · by_cases hji : j = i
    · subst hji
      refine Eq.trans ?_ hUs
      congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        lower_mem_lowerSet, and_true]
      exact ⟨fun h => h.resolve_left (not_lower_mem_Good hPl w), Or.inr⟩
    · have hj' : (j : ℕ) < i := by
        have : (j : ℕ) ≠ i := fun h => hji (Fin.ext h)
        omega
      refine Eq.trans ?_ (h2 j hj')
      congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        lower_mem_lowerSet, hji, and_false, or_false]

theorem union_sdiff_lowerSet {i : Fin r} {Pl : Finset (Elem V E r p s)} (hPl : Pl ∈ Good i)
    (U : Finset V) : (Pl ∪ lowerSet U i) \ lowerSet univ i = Pl := by
  ext x
  rw [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨h | h, hn⟩
    · exact h
    · obtain ⟨w, -, rfl⟩ := mem_lowerSet.1 h
      exact absurd (mem_lowerSet.2 ⟨w, Finset.mem_univ _, rfl⟩) hn
  · intro h
    refine ⟨Or.inl h, fun hx => ?_⟩
    obtain ⟨w, -, rfl⟩ := mem_lowerSet.1 hx
    exact not_lower_mem_Good hPl w h

theorem filter_union_lowerSet {i : Fin r} {Pl : Finset (Elem V E r p s)} (hPl : Pl ∈ Good i)
    (U : Finset V) :
    univ.filter (fun w => (lower w i : Elem V E r p s) ∈ Pl ∪ lowerSet U i) = U := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, lower_mem_lowerSet,
    and_true]
  exact ⟨fun h => h.resolve_left (not_lower_mem_Good hPl w), Or.inr⟩

theorem sdiff_mem_Good {i : Fin r} {Pl : Finset (Elem V E r p s)}
    (h : Pl ∈ Good ((i : ℕ) + 1)) : Pl \ lowerSet univ i ∈ Good i := by
  obtain ⟨h1, h2⟩ := mem_Good.1 h
  refine mem_Good.2 ⟨fun x hx => ?_, fun j hj => ?_⟩
  · rw [Finset.mem_sdiff] at hx
    obtain ⟨w, j, rfl, hj⟩ := h1 x hx.1
    refine ⟨w, j, rfl, ?_⟩
    have : (j : ℕ) ≠ i := fun hji =>
      hx.2 (mem_lowerSet.2 ⟨w, Finset.mem_univ _, by rw [Fin.ext hji]⟩)
    omega
  · have hji : j ≠ i := fun h' => by rw [h'] at hj; exact lt_irrefl _ hj
    refine Eq.trans ?_ (h2 j (by omega))
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      lower_mem_lowerSet, hji, and_false, not_false_eq_true, and_true]

theorem filter_mem_powersetCard {i : Fin r} {Pl : Finset (Elem V E r p s)}
    (h : Pl ∈ Good ((i : ℕ) + 1)) :
    univ.filter (fun w => (lower w i : Elem V E r p s) ∈ Pl) ∈ powersetCard s univ :=
  Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, (mem_Good.1 h).2 i (by omega)⟩

omit [Fintype E] in
theorem sdiff_union_filter (i : Fin r) (Pl : Finset (Elem V E r p s)) :
    Pl \ lowerSet univ i ∪ lowerSet (univ.filter (fun w => (lower w i : Elem V E r p s) ∈ Pl)) i =
      Pl := by
  ext x
  rw [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (⟨h, -⟩ | h)
    · exact h
    · obtain ⟨w, hw, rfl⟩ := mem_lowerSet.1 h
      exact (Finset.mem_filter.1 hw).2
  · intro hx
    by_cases hxi : x ∈ lowerSet univ i
    · right
      obtain ⟨w, -, rfl⟩ := mem_lowerSet.1 hxi
      exact mem_lowerSet.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, rfl⟩
    · exact Or.inl ⟨hx, hxi⟩

/-- After all color gaps, `r s` lowers are placed. -/
theorem card_of_mem_Good {Pl : Finset (Elem V E r p s)} (h : Pl ∈ Good r) :
    Pl.card = r * s := by
  obtain ⟨h1, h2⟩ := mem_Good.1 h
  have hPl : Pl = univ.biUnion
      (fun j : Fin r => lowerSet (univ.filter (fun w => (lower w j : Elem V E r p s) ∈ Pl)) j) := by
    ext x
    rw [Finset.mem_biUnion]
    constructor
    · intro hx
      obtain ⟨w, j, rfl, -⟩ := h1 x hx
      exact ⟨j, Finset.mem_univ _, mem_lowerSet.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩,
        rfl⟩⟩
    · rintro ⟨j, -, hx⟩
      obtain ⟨w, hw, rfl⟩ := mem_lowerSet.1 hx
      exact (Finset.mem_filter.1 hw).2
  rw [hPl, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (fun j _ => by rw [card_lowerSet, h2 j j.isLt]), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro j _ j' _ hjj
    show Disjoint (lowerSet _ j) (lowerSet _ j')
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨w, -, rfl⟩ := mem_lowerSet.1 hx
    exact hjj ((lower_mem_lowerSet.1 hx').2)

/-- A placement of `r s` lowers that is compatible with a coloring `k` is the placement of
`k`, and then `k` is balanced. -/
theorem good_compat_iff (hn : Fintype.card V = r * s) {k : V → Fin r}
    {Pl : Finset (Elem V E r p s)} :
    (Pl ∈ Good r ∧ ∀ w, (lower w (k w) : Elem V E r p s) ∈ Pl) ↔
      (Balanced s k ∧ Pl = lowerSetK k) := by
  constructor
  · rintro ⟨hG, hc⟩
    have hsub : (lowerSetK k : Finset (Elem V E r p s)) ⊆ Pl := by
      intro x hx
      obtain ⟨w, rfl⟩ := mem_lowerSetK.1 hx
      exact hc w
    have heq : lowerSetK k = Pl := Finset.eq_of_subset_of_card_le hsub
      (by rw [card_of_mem_Good hG, card_lowerSetK, hn])
    refine ⟨fun j => ?_, heq.symm⟩
    rw [← (mem_Good.1 hG).2 j j.isLt]
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← heq, lower_mem_lowerSetK]
  · rintro ⟨hb, rfl⟩
    refine ⟨mem_Good.2 ⟨fun x hx => ?_, fun j _ => ?_⟩, fun w => mem_lowerSetK.2 ⟨w, rfl⟩⟩
    · obtain ⟨w, rfl⟩ := mem_lowerSetK.1 hx
      exact ⟨w, k w, rfl, (k w).isLt⟩
    · refine Eq.trans ?_ (hb j)
      congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lower_mem_lowerSetK]

end Good

section Residue

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {r p s : ℕ} {left right : E → V}

/-- One color gap: the placements of the first `i` gaps, extended by the `s`-sets of lowers of
level `i`, are the placements of the first `i + 1` gaps. -/
theorem color_step (hp : p.Prime) (hsp : s < p)
    (hN : (univ.filter (fun x : Elem V E r p s => x.petal = true)).card < p) (i : ℕ)
    (hi : i < r) :
    ∑ Pl ∈ (Good i : Finset (Finset (Elem V E r p s))),
        ((extCount (prec left right) (Rem i Pl) : ℕ) : ZMod p) =
      (((p - s - 1).factorial * s.factorial * (p - 1).factorial : ℕ) : ZMod p) *
        ∑ Pl ∈ (Good (i + 1) : Finset (Finset (Elem V E r p s))),
          ((extCount (prec left right) (Rem (i + 1) Pl) : ℕ) : ZMod p) := by
  set c : ZMod p := (((p - s - 1).factorial * s.factorial * (p - 1).factorial : ℕ) : ZMod p)
  let I : Fin r := ⟨i, hi⟩
  calc ∑ Pl ∈ (Good i : Finset (Finset (Elem V E r p s))),
          ((extCount (prec left right) (Rem i Pl) : ℕ) : ZMod p)
      = ∑ Pl ∈ (Good i : Finset (Finset (Elem V E r p s))), c *
          ∑ U ∈ powersetCard s (univ : Finset V),
            ((extCount (prec left right) (Rem (i + 1) (Pl ∪ lowerSet U I)) : ℕ) : ZMod p) := by
        refine Finset.sum_congr rfl fun Pl hPl => ?_
        rw [extCount_rem _ (by omega), Nat.cast_sum]
        simp only [Nat.cast_mul]
        exact color_level hp hsp hN I Pl (fun x hx => by
            obtain ⟨w, j, rfl, hj⟩ := (mem_Good.1 hPl).1 x hx
            exact ⟨w, j, rfl, hj⟩)
          (fun P => ((extCount (prec left right) (Rem (i + 1) (Pl ∪ P)) : ℕ) : ZMod p))
    _ = c * ∑ x ∈ (Good i : Finset (Finset (Elem V E r p s))) ×ˢ powersetCard s (univ : Finset V),
          ((extCount (prec left right) (Rem (i + 1) (x.1 ∪ lowerSet x.2 I)) : ℕ) : ZMod p) := by
        rw [← Finset.mul_sum, Finset.sum_product]
    _ = c * ∑ Pl ∈ (Good (i + 1) : Finset (Finset (Elem V E r p s))),
          ((extCount (prec left right) (Rem (i + 1) Pl) : ℕ) : ZMod p) := by
        congr 1
        refine Finset.sum_nbij' (fun x => x.1 ∪ lowerSet x.2 I)
          (fun Pl => (Pl \ lowerSet univ I,
            univ.filter (fun w => (lower w I : Elem V E r p s) ∈ Pl))) ?_ ?_ ?_ ?_ ?_
        · rintro ⟨Pl, U⟩ hx
          rw [Finset.mem_product] at hx
          exact union_mem_Good (i := I) hx.1 hx.2
        · intro Pl hPl
          exact Finset.mem_product.2 ⟨sdiff_mem_Good (i := I) hPl,
            filter_mem_powersetCard (i := I) hPl⟩
        · rintro ⟨Pl, U⟩ hx
          rw [Finset.mem_product] at hx
          exact Prod.ext (union_sdiff_lowerSet (i := I) hx.1 U)
            (filter_union_lowerSet (i := I) hx.1 U)
        · intro Pl _
          exact sdiff_union_filter I Pl
        · intro x _
          rfl

/-- All color gaps. -/
theorem color_induction (hp : p.Prime) (hsp : s < p)
    (hN : (univ.filter (fun x : Elem V E r p s => x.petal = true)).card < p) (i : ℕ)
    (hi : i ≤ r) :
    ((extCount (prec left right) (Rem 0 (∅ : Finset (Elem V E r p s))) : ℕ) : ZMod p) =
      (((p - s - 1).factorial * s.factorial * (p - 1).factorial : ℕ) : ZMod p) ^ i *
        ∑ Pl ∈ (Good i : Finset (Finset (Elem V E r p s))),
          ((extCount (prec left right) (Rem i Pl) : ℕ) : ZMod p) := by
  induction i with
  | zero => rw [pow_zero, one_mul, Good_zero, Finset.sum_singleton]
  | succ i ih =>
    rw [ih (by omega), color_step hp hsp hN i (by omega), ← mul_assoc, ← pow_succ]

/-- The vertex and edge gaps, after the lowers `Pl` are placed. -/
theorem vertex_edge_step (hp : p.Prime)
    (hN : (univ.filter (fun x : Elem V E r p s => x.petal = true)).card < p)
    {Pl : Finset (Elem V E r p s)} (hPl : ∀ x ∈ Pl, ∃ w, ∃ j : Fin r, x = lower w j) :
    ((extCount (prec left right) (Rem r Pl) : ℕ) : ZMod p) =
      (((Fintype.card V).factorial * (p - 2).factorial ^ Fintype.card V * (p - 1).factorial :
          ℕ) : ZMod p) *
      (((Fintype.card E).factorial * (p - 2).factorial ^ Fintype.card E * (p - 1).factorial :
          ℕ) : ZMod p) *
        ∑ k ∈ univ.filter (fun k : V → Fin r =>
            (∀ w, (lower w (k w) : Elem V E r p s) ∈ Pl) ∧ Proper left right k),
          ((extCount (prec left right) (univ.filter (fun x : Elem V E r p s =>
            x.petal = true ∧ x ∉ Pl ∪ upperSet k ∪ pairSet left right k)) : ℕ) : ZMod p) := by
  set ce : ZMod p :=
    (((Fintype.card E).factorial * (p - 2).factorial ^ Fintype.card E * (p - 1).factorial :
      ℕ) : ZMod p)
  have hstep : ∀ k ∈ univ.filter (fun k : V → Fin r => ∀ w, (lower w (k w) : Elem V E r p s) ∈ Pl),
      ((extCount (prec left right) (Rem (r + 1) (Pl ∪ upperSet k)) : ℕ) : ZMod p) =
        ce * if Proper left right k then
          ((extCount (prec left right) (univ.filter (fun x : Elem V E r p s =>
            x.petal = true ∧ x ∉ Pl ∪ upperSet k ∪ pairSet left right k)) : ℕ) : ZMod p)
          else 0 := by
    intro k hk
    have hcompat := (Finset.mem_filter.1 hk).2
    rw [extCount_rem _ (by omega), Nat.cast_sum]
    simp only [Nat.cast_mul]
    rw [edge_level hp hN k (Pl ∪ upperSet k) ?_ ?_ ?_
      (fun P => ((extCount (prec left right) (Rem (r + 1 + 1) (Pl ∪ upperSet k ∪ P)) : ℕ) :
        ZMod p))]
    · congr 1
      rw [Finset.sum_filter, Fintype.sum_unique]
      split_ifs
      · rw [extCount_rem_last]
      · rfl
    · intro x hx e i j h
      subst h
      rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨w, j', h⟩ := hPl _ hx
        exact absurd h (by simp)
      · obtain ⟨w, h⟩ := mem_upperSet.1 hx
        exact absurd h (by simp)
    · intro w j
      rw [Finset.mem_union, mem_upperSet]
      constructor
      · rintro (h | ⟨w', h⟩)
        · obtain ⟨w', j', h⟩ := hPl _ h
          exact absurd h (by simp)
        · obtain ⟨rfl, rfl⟩ := Elem.upper.inj h
          rfl
      · rintro rfl
        exact Or.inr ⟨w, rfl⟩
    · intro w
      exact Finset.mem_union_left _ (hcompat w)
  rw [extCount_rem _ (by omega), Nat.cast_sum]
  simp only [Nat.cast_mul]
  rw [vertex_level hp hN Pl hPl
      (fun P => ((extCount (prec left right) (Rem (r + 1) (Pl ∪ P)) : ℕ) : ZMod p)),
    Finset.sum_congr rfl hstep, ← Finset.mul_sum, ← Finset.sum_filter, Finset.filter_filter]
  push_cast
  ring

/-- Reindexing the surviving placements by balanced proper colorings. -/
theorem sum_Good_compat (hn : Fintype.card V = r * s)
    (X : Finset (Elem V E r p s) → (V → Fin r) → ZMod p) :
    ∑ Pl ∈ (Good r : Finset (Finset (Elem V E r p s))),
        ∑ k ∈ univ.filter (fun k : V → Fin r =>
          (∀ w, (lower w (k w) : Elem V E r p s) ∈ Pl) ∧ Proper left right k), X Pl k =
      ∑ k ∈ univ.filter (fun k : V → Fin r => Balanced s k ∧ Proper left right k),
        X (lowerSetK k) k := by
  rw [Finset.sum_comm' (t' := univ.filter (fun k : V → Fin r => Balanced s k ∧ Proper left right k))
    (s' := fun k => ({lowerSetK k} : Finset (Finset (Elem V E r p s))))]
  · exact Finset.sum_congr rfl fun k _ => Finset.sum_singleton _ _
  · intro Pl k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hG, hc, hpr⟩
      obtain ⟨hb, rfl⟩ := (good_compat_iff hn).1 ⟨hG, hc⟩
      exact ⟨rfl, hb, hpr⟩
    · rintro ⟨rfl, hb, hpr⟩
      obtain ⟨hG, hc⟩ := (good_compat_iff (E := E) (p := p) hn).2 ⟨hb, rfl⟩
      exact ⟨hG, hc, hpr⟩

/-- The factor `A_p` of the residue. -/
def residueFactor (V : Type u) (E : Type v) [Fintype V] [Fintype E] (r p s : ℕ) : ℕ :=
  ((p - s - 1).factorial * s.factorial * (p - 1).factorial) ^ r *
    ((Fintype.card V).factorial * (p - 2).factorial ^ Fintype.card V * (p - 1).factorial) *
    ((Fintype.card E).factorial * (p - 2).factorial ^ Fintype.card E * (p - 1).factorial)

omit [DecidableEq V] [DecidableEq E] in
/-- `A_p` is prime to `p`. -/
theorem residueFactor_coprime (hp : p.Prime) (hsp : s < p) (hn : Fintype.card V < p)
    (hm : Fintype.card E < p) : ¬ p ∣ residueFactor V E r p s := by
  have hp2 := hp.two_le
  have hf : ∀ x, x < p → Nat.Coprime p x.factorial := fun x hx =>
    (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => by
      rw [hp.dvd_factorial] at h
      omega
  rw [← Nat.Prime.coprime_iff_not_dvd hp, residueFactor]
  refine Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ ?_) ?_) ?_
  · exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (hf _ (by omega)) (hf _ hsp))
      (hf _ (by omega))
  · exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (hf _ hn)
      (Nat.Coprime.pow_right _ (hf _ (by omega)))) (hf _ (by omega))
  · exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (hf _ hm)
      (Nat.Coprime.pow_right _ (hf _ (by omega)))) (hf _ (by omega))

/-- **The residue.** For a prime `p` above `s` and the number of petals, with `|V| = r s`,
`e(P'(p)) ≡ A_p · M (mod p)`. -/
theorem extCount_residue (hp : p.Prime) (hsp : s < p) (hNp : Fintype.card (Petal V E r) < p)
    (hn : Fintype.card V = r * s) :
    ((extCount (prec left right) (univ : Finset (Elem V E r p s)) : ℕ) : ZMod p) =
      ((residueFactor V E r p s : ℕ) : ZMod p) *
        ((petalSum (V := V) (E := E) (r := r) s left right : ℕ) : ZMod p) := by
  have hN : (univ.filter (fun x : Elem V E r p s => x.petal = true)).card < p := by
    rw [card_petals]
    exact hNp
  rw [extCount_univ, color_induction hp hsp hN r le_rfl,
    Finset.sum_congr rfl (fun Pl hPl => vertex_edge_step hp hN (lowers_of_mem_Good hPl)),
    ← Finset.mul_sum, sum_Good_compat hn, petalSum, Nat.cast_sum,
    Finset.sum_congr rfl (fun k _ => by rw [extCount_leftover]), residueFactor]
  push_cast
  ring

end Residue

end HasseTreedepth
