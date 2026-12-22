import MathProofs.HasseTreedepth.ColorLevel
import MathProofs.HasseTreedepth.Colorings

/-!
# The vertex and edge gaps

Each vertex (edge) stalk has `p - 1` elements and needs exactly one petal `upper w _`
(`pair e _ _`) above it. Modulo `p`, a placement leaving some stalk without its petal, or
placing the wrong number of petals, contributes nothing (`prime_dvd_extCount_of_stick`); the
remaining placements are `upperSet k` for maps `k` compatible with the placed lowers, and then
`pairSet k` for proper `k`, each contributing a fixed nonzero residue (`extCount_blocks_mod`).
-/

universe u v

namespace HasseTreedepth

open Elem Finset

/-- `n (p - 1) + a` is not a multiple of `p` when `n ≤ a < n + p` and `a ≠ n`. -/
theorem not_dvd_stalks {p n a : ℕ} (hna : n ≤ a) (hap : a < n + p) (hne : a ≠ n) :
    ¬ p ∣ n * (p - 1) + a := by
  intro h
  have h1 : n * (p - 1) + n = n * p := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  have h2 : n * (p - 1) + a = n * p + (a - n) := by omega
  rw [h2] at h
  have h3 : p ∣ a - n := (Nat.dvd_add_right (dvd_mul_left p n)).1 h
  have := Nat.le_of_dvd (by omega) h3
  omega

section Owners

variable {V : Type u} {E : Type v} {r p s : ℕ}

/-- The vertex owning an element of a vertex stalk or an upper petal. -/
def vertexOwner : Elem V E r p s → Option V
  | vertexLeaf w _ => some w
  | vertexTop w => some w
  | upper w _ => some w
  | _ => none

/-- The edge owning an element of an edge stalk or a pair petal. -/
def edgeOwner : Elem V E r p s → Option E
  | edgeLeaf e _ => some e
  | edgeTop e => some e
  | pair e _ _ => some e
  | _ => none

variable {left right : E → V}

theorem vertexOwner_of_loc {a b : Elem V E r p s} (ha : vertexOwner a ≠ none)
    (hb : vertexOwner b ≠ none) (h : Loc left right a b) : vertexOwner a = vertexOwner b := by
  cases a <;> cases b <;> simp_all [Loc, vertexOwner]

theorem edgeOwner_of_loc {a b : Elem V E r p s} (ha : edgeOwner a ≠ none)
    (hb : edgeOwner b ≠ none) (h : Loc left right a b) : edgeOwner a = edgeOwner b := by
  cases a <;> cases b <;> simp_all [Loc, edgeOwner]

/-- Elements with different owners are not locally related. -/
theorem not_loc_of_vertexOwner {a b : Elem V E r p s} {w w' : V} (hw : w ≠ w')
    (ha : vertexOwner a = some w) (hb : vertexOwner b = some w') :
    ¬ Loc left right a b ∧ ¬ Loc left right b a := by
  refine ⟨fun h => hw ?_, fun h => hw ?_⟩
  · have := vertexOwner_of_loc (by rw [ha]; simp) (by rw [hb]; simp) h
    rw [ha, hb] at this
    exact Option.some_injective _ this
  · have := vertexOwner_of_loc (by rw [hb]; simp) (by rw [ha]; simp) h
    rw [ha, hb] at this
    exact (Option.some_injective _ this).symm

theorem not_loc_of_edgeOwner {a b : Elem V E r p s} {e e' : E} (he : e ≠ e')
    (ha : edgeOwner a = some e) (hb : edgeOwner b = some e') :
    ¬ Loc left right a b ∧ ¬ Loc left right b a := by
  refine ⟨fun h => he ?_, fun h => he ?_⟩
  · have := edgeOwner_of_loc (by rw [ha]; simp) (by rw [hb]; simp) h
    rw [ha, hb] at this
    exact Option.some_injective _ this
  · have := edgeOwner_of_loc (by rw [hb]; simp) (by rw [ha]; simp) h
    rw [ha, hb] at this
    exact (Option.some_injective _ this).symm

/-- The local neighbours of a vertex stalk. -/
theorem loc_vertexStalk {w : V} {a b : Elem V E r p s}
    (ha : (∃ c, a = vertexLeaf w c) ∨ a = vertexTop w)
    (h : Loc left right a b ∨ Loc left right b a) :
    ((∃ c, b = vertexLeaf w c) ∨ b = vertexTop w) ∨ ∃ j, b = upper w j := by
  rcases ha with ⟨c, rfl⟩ | rfl <;> cases b <;> simp_all [Loc]

/-- The local neighbours of an edge stalk. -/
theorem loc_edgeStalk {e : E} {a b : Elem V E r p s}
    (ha : (∃ c, a = edgeLeaf e c) ∨ a = edgeTop e)
    (h : Loc left right a b ∨ Loc left right b a) :
    ((∃ c, b = edgeLeaf e c) ∨ b = edgeTop e) ∨ ∃ i j, b = pair e i j := by
  rcases ha with ⟨c, rfl⟩ | rfl <;> cases b <;> simp_all [Loc]

end Owners

section Levels

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {r p s : ℕ} {left right : E → V}

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem vertexOwner_of_mem_vertexStalk {w : V} {x : Elem V E r p s}
    (hx : (∃ c, x = vertexLeaf w c) ∨ x = vertexTop w) : vertexOwner x = some w := by
  rcases hx with ⟨c, rfl⟩ | rfl <;> rfl

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem edgeOwner_of_mem_edgeStalk {e : E} {x : Elem V E r p s}
    (hx : (∃ c, x = edgeLeaf e c) ∨ x = edgeTop e) : edgeOwner x = some e := by
  rcases hx with ⟨c, rfl⟩ | rfl <;> rfl

omit [Fintype V] [Fintype E] in
theorem vertexOwner_of_mem_vertexBlock {w : V} {j : Fin r} {x : Elem V E r p s}
    (hx : x ∈ vertexStalk w ∪ {upper w j}) : vertexOwner x = some w := by
  rcases Finset.mem_union.1 hx with hx | hx
  · exact vertexOwner_of_mem_vertexStalk (mem_vertexStalk.1 hx)
  · rw [Finset.mem_singleton.1 hx]
    rfl

omit [Fintype V] [Fintype E] in
theorem edgeOwner_of_mem_edgeBlock {e : E} {i j : Fin r} {x : Elem V E r p s}
    (hx : x ∈ edgeStalk e ∪ {pair e i j}) : edgeOwner x = some e := by
  rcases Finset.mem_union.1 hx with hx | hx
  · exact edgeOwner_of_mem_edgeStalk (mem_edgeStalk.1 hx)
  · rw [Finset.mem_singleton.1 hx]
    rfl

omit [DecidableEq V] [DecidableEq E] in
theorem not_mem_Forced_of_petal {ℓ : ℕ} {x : Elem V E r p s} (hx : x.petal = true) :
    x ∉ Forced ℓ := fun h => by
  rw [(mem_Forced.1 h).1] at hx
  exact Bool.false_ne_true hx

theorem mem_of_mem_forced_union {ℓ : ℕ} {P : Finset (Elem V E r p s)} {x : Elem V E r p s}
    (hx : x ∈ Forced ℓ ∪ P) (hxp : x.petal = true) : x ∈ P :=
  (Finset.mem_union.1 hx).resolve_left (not_mem_Forced_of_petal hxp)

/-- Removing part of the forced set from `Forced ℓ ∪ P`, for a set `P` of petals. -/
theorem card_forced_union_sdiff {ℓ : ℕ} {P Q : Finset (Elem V E r p s)}
    (hP : ∀ x ∈ P, x.petal = true) (hQ : Q ⊆ Forced ℓ) :
    ((Forced ℓ ∪ P) \ Q).card = (Forced ℓ \ Q).card + P.card := by
  have hPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    exact not_mem_Forced_of_petal (hP x hxP) (hQ hxQ)
  have hFP : Disjoint (Forced ℓ \ Q) P := by
    rw [Finset.disjoint_left]
    intro x hx hxP
    exact not_mem_Forced_of_petal (hP x hxP) (Finset.mem_sdiff.1 hx).1
  rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hPQ,
    Finset.card_union_of_disjoint hFP]

theorem card_forced_vertex_sdiff (hp : 2 ≤ p) :
    ((Forced r : Finset (Elem V E r p s)) \ stickSet ⟨r, by omega⟩).card =
      Fintype.card V * (p - 1) := by
  rw [forced_vertex, Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint,
    Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (fun w _ => card_vertexStalk w), Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
    congr 1
    omega
  · intro w _ w' _ hw
    show Disjoint (vertexStalk w) (vertexStalk w')
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := vertexOwner_of_mem_vertexStalk (mem_vertexStalk.1 hx)
    rw [vertexOwner_of_mem_vertexStalk (mem_vertexStalk.1 hx')] at h1
    exact hw (Option.some_injective _ h1).symm
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨w, -, hxw⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨c, rfl⟩ := mem_stickSet.1 hx'
    rw [mem_vertexStalk] at hxw
    simp at hxw

theorem card_forced_edge_sdiff (hp : 2 ≤ p) :
    ((Forced (r + 1) : Finset (Elem V E r p s)) \ stickSet ⟨r + 1, by omega⟩).card =
      Fintype.card E * (p - 1) := by
  rw [forced_edge, Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint,
    Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (fun e _ => card_edgeStalk e), Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
    congr 1
    omega
  · intro e _ e' _ he
    show Disjoint (edgeStalk e) (edgeStalk e')
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := edgeOwner_of_mem_edgeStalk (mem_edgeStalk.1 hx)
    rw [edgeOwner_of_mem_edgeStalk (mem_edgeStalk.1 hx')] at h1
    exact he (Option.some_injective _ h1).symm
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨e, -, hxe⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨c, rfl⟩ := mem_stickSet.1 hx'
    rw [mem_edgeStalk] at hxe
    simp at hxe

/-- The contribution of the vertex gap, given placed lowers `Pl`. -/
theorem vertex_level (hp : p.Prime)
    (hN : (univ.filter (fun x : Elem V E r p s => x.petal = true)).card < p)
    (Pl : Finset (Elem V E r p s)) (hPl : ∀ x ∈ Pl, ∃ w, ∃ j : Fin r, x = lower w j)
    (Y : Finset (Elem V E r p s) → ZMod p) :
    ∑ P ∈ Opts left right r Pl,
        ((extCount (prec left right) (Forced r ∪ P) : ℕ) : ZMod p) * Y P =
      (((Fintype.card V).factorial * (p - 2).factorial ^ Fintype.card V * (p - 1).factorial :
          ℕ) : ZMod p) *
        ∑ k ∈ univ.filter (fun k : V → Fin r => ∀ w, (lower w (k w) : Elem V E r p s) ∈ Pl),
          Y (upperSet k) := by
  have hp2 := hp.two_le
  have hrℓ : r ≤ r + 2 := by omega
  have hQF : (stickSet ⟨r, by omega⟩ : Finset (Elem V E r p s)) ⊆ Forced r := by
    intro x hx
    rw [forced_vertex]
    exact Finset.mem_union_left _ hx
  have hQsub : ∀ {P : Finset (Elem V E r p s)},
      (stickSet ⟨r, by omega⟩ : Finset (Elem V E r p s)) ⊆ Forced r ∪ P :=
    fun hx => Finset.mem_union_left _ (hQF hx)
  have hstick : ∀ {P : Finset (Elem V E r p s)}, P ⊆ Avail r Pl →
      Separated (prec left right) (stickSet ⟨r, by omega⟩)
        ((Forced r ∪ P) \ stickSet ⟨r, by omega⟩) := by
    intro P hP
    refine separated_of_gap hrℓ hP hQsub Finset.sdiff_subset fun a ha b _ => ?_
    obtain ⟨a', rfl⟩ := mem_stickSet.1 ha
    exact ⟨not_loc_stick_left _ _ _, not_loc_stick_right _ _ _⟩
  have hStalkF : ∀ w, (vertexStalk w : Finset (Elem V E r p s)) ⊆ Forced r := by
    intro w x hx
    rw [forced_vertex]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, hx⟩)
  have hupNotPl : ∀ w j, (upper w j : Elem V E r p s) ∉ Pl := by
    intro w j h
    obtain ⟨w', j', h'⟩ := hPl _ h
    exact absurd h' (by simp)
  refine sum_split_mod _ _ upperSet ?_ ?_
    (fun P => extCount (prec left right) (Forced r ∪ P)) Y _ ?_ ?_
  · intro k hk
    have hk' := (Finset.mem_filter.1 hk).2
    rw [mem_Opts]
    refine ⟨fun x hx => ?_, fun y hy x hxp hxPl hxy => ?_⟩
    · obtain ⟨w, rfl⟩ := mem_upperSet.1 hx
      exact mem_Avail.2 ⟨rfl, hupNotPl _ _, by simp only [down]; omega⟩
    · obtain ⟨w, rfl⟩ := mem_upperSet.1 hy
      rw [prec_iff_loc (by rw [up_of_petal hxp]; simp only [down]; omega)] at hxy
      cases x with
      | lower w' i =>
        obtain ⟨rfl, rfl⟩ : w' = w ∧ i = k w := hxy
        exact absurd (hk' w') hxPl
      | _ => simp [Loc, Elem.petal] at hxy hxp
  · intro k _ k' _ h
    funext w
    have hw : (upper w (k w) : Elem V E r p s) ∈ upperSet k' := h ▸ mem_upperSet.2 ⟨w, rfl⟩
    obtain ⟨w', hw'⟩ := mem_upperSet.1 hw
    obtain ⟨rfl, h2⟩ := Elem.upper.inj hw'
    exact h2
  · intro k _
    have hset : (Forced r ∪ upperSet k : Finset (Elem V E r p s)) =
        univ.biUnion (fun w => vertexStalk w ∪ {upper w (k w)}) ∪ stickSet ⟨r, by omega⟩ := by
      ext x
      simp only [forced_vertex, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_singleton, mem_upperSet]
      constructor
      · rintro ((h | ⟨w, h⟩) | ⟨w, h⟩)
        · exact Or.inr h
        · exact Or.inl ⟨w, Or.inl h⟩
        · exact Or.inl ⟨w, Or.inr h⟩
      · rintro (⟨w, h | h⟩ | h)
        · exact Or.inl (Or.inr ⟨w, h⟩)
        · exact Or.inr ⟨w, h⟩
        · exact Or.inl (Or.inl h)
    have hsep : ∀ w, ∀ a ∈ (vertexStalk w ∪ {upper w (k w)} : Finset (Elem V E r p s)),
        ∀ b ∈ (stickSet ⟨r, by omega⟩ : Finset (Elem V E r p s)),
          ¬ prec left right a b ∧ ¬ prec left right b a := by
      intro w a ha b hb
      have hblock : (vertexStalk w ∪ {upper w (k w)} : Finset (Elem V E r p s)) ⊆
          Forced r ∪ upperSet k := by
        intro x hx
        rcases Finset.mem_union.1 hx with hx | hx
        · exact Finset.mem_union_left _ (hStalkF w hx)
        · rw [Finset.mem_singleton.1 hx]
          exact Finset.mem_union_right _ (mem_upperSet.2 ⟨w, rfl⟩)
      have hUA : (upperSet k : Finset (Elem V E r p s)) ⊆ Avail r Pl := by
        intro x hx
        obtain ⟨w', rfl⟩ := mem_upperSet.1 hx
        exact mem_Avail.2 ⟨rfl, hupNotPl _ _, by simp only [down]; omega⟩
      refine separated_of_gap hrℓ hUA hblock hQsub (fun a _ b hb => ?_) a ha b hb
      obtain ⟨c, rfl⟩ := mem_stickSet.1 hb
      exact ⟨not_loc_stick_right _ _ _, not_loc_stick_left _ _ _⟩
    rw [hset, extCount_blocks_mod hp univ (fun w => vertexStalk w ∪ {upper w (k w)}) _
      (card_stickSet _)]
    · simp only [extCount_vertexBlock, extCount_stickSet, Finset.prod_const, Finset.card_univ]
      push_cast
      ring
    · intro w _
      rw [Finset.card_union_of_disjoint, card_vertexStalk, Finset.card_singleton]
      · omega
      · rw [Finset.disjoint_singleton_right, mem_vertexStalk]
        simp
    · intro w _ w' _ hw
      rw [Finset.disjoint_left]
      intro x hx hx'
      have h1 := vertexOwner_of_mem_vertexBlock hx
      rw [vertexOwner_of_mem_vertexBlock hx'] at h1
      exact hw (Option.some_injective _ h1).symm
    · intro w _
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨c, rfl⟩ := mem_stickSet.1 hx'
      exact absurd (vertexOwner_of_mem_vertexBlock hx) (by simp [vertexOwner])
    · intro w _ w' _ hw a ha b hb
      have hUA : (upperSet k : Finset (Elem V E r p s)) ⊆ Avail r Pl := by
        intro x hx
        obtain ⟨w'', rfl⟩ := mem_upperSet.1 hx
        exact mem_Avail.2 ⟨rfl, hupNotPl _ _, by simp only [down]; omega⟩
      have hblock : ∀ w, (vertexStalk w ∪ {upper w (k w)} : Finset (Elem V E r p s)) ⊆
          Forced r ∪ upperSet k := by
        intro w x hx
        rcases Finset.mem_union.1 hx with hx | hx
        · exact Finset.mem_union_left _ (hStalkF w hx)
        · rw [Finset.mem_singleton.1 hx]
          exact Finset.mem_union_right _ (mem_upperSet.2 ⟨w, rfl⟩)
      refine separated_of_gap hrℓ hUA (hblock w) (hblock w') (fun a ha b hb => ?_) a ha b hb
      exact not_loc_of_vertexOwner hw (vertexOwner_of_mem_vertexBlock ha)
        (vertexOwner_of_mem_vertexBlock hb)
    · intro w _
      exact hsep w
  · intro P hP hPbad
    obtain ⟨hPA, hPdc⟩ := mem_Opts.1 hP
    have hPpet : ∀ x ∈ P, x.petal = true := fun x hx => petal_of_mem_Opts hP hx
    by_cases hmiss : ∃ w, ∀ j, (upper w j : Elem V E r p s) ∉ P
    · obtain ⟨w, hw⟩ := hmiss
      have hCS : (vertexStalk w : Finset (Elem V E r p s)) ⊆ Forced r ∪ P :=
        fun x hx => Finset.mem_union_left _ (hStalkF w hx)
      refine prime_dvd_extCount_of_stick hp (Q := stickSet ⟨r, by omega⟩) (C := vertexStalk w)
        hQsub ?_ (card_stickSet _) ?_ (hstick hPA) ?_
      · intro x hx
        rw [Finset.mem_sdiff]
        refine ⟨hCS hx, fun h => ?_⟩
        obtain ⟨c, rfl⟩ := mem_stickSet.1 h
        rw [mem_vertexStalk] at hx
        simp at hx
      · rw [card_vertexStalk]
        intro h
        have := Nat.le_of_dvd (by omega) h
        omega
      · refine separated_of_gap hrℓ hPA hCS
          (fun y hy => (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hy).1).1) fun a ha b hb => ?_
        have hbC := (Finset.mem_sdiff.1 hb).2
        have hbS := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hb).1).1
        have key : ∀ h : Loc left right a b ∨ Loc left right b a, False := by
          intro h
          rcases loc_vertexStalk (mem_vertexStalk.1 ha) h with h' | ⟨j, rfl⟩
          · exact hbC (mem_vertexStalk.2 h')
          · exact hw j (mem_of_mem_forced_union hbS rfl)
        exact ⟨fun h => key (Or.inl h), fun h => key (Or.inr h)⟩
    · have hall : ∀ w, ∃ j, (upper w j : Elem V E r p s) ∈ P := by
        intro w
        by_contra h
        exact hmiss ⟨w, fun j hj => h ⟨j, hj⟩⟩
      choose k hk using hall
      have hsub : (upperSet k : Finset (Elem V E r p s)) ⊆ P := by
        intro x hx
        obtain ⟨w, rfl⟩ := mem_upperSet.1 hx
        exact hk w
      have hnP : Fintype.card V ≤ P.card := by
        have := Finset.card_le_card hsub
        rwa [card_upperSet] at this
      have hPp : P.card < p := card_lt_of_petals hPpet hN
      have hPn : P.card ≠ Fintype.card V := by
        intro hc
        have hPeq : upperSet k = P :=
          Finset.eq_of_subset_of_card_le hsub (by rw [card_upperSet, hc])
        refine hPbad k (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun w => ?_⟩) hPeq
        by_contra hlow
        have := hPdc (upper w (k w)) (hk w) (lower w (k w)) rfl hlow
          (prec_of_loc (by simp [Loc]))
        rw [← hPeq] at this
        obtain ⟨w', h⟩ := mem_upperSet.1 this
        exact absurd h (by simp)
      refine prime_dvd_extCount_of_stick hp (Q := stickSet ⟨r, by omega⟩)
        (C := (Forced r ∪ P) \ stickSet ⟨r, by omega⟩) hQsub (Finset.Subset.refl _)
        (card_stickSet _) ?_ (hstick hPA) ?_
      · rw [card_forced_union_sdiff hPpet hQF, card_forced_vertex_sdiff hp2]
        exact not_dvd_stalks hnP (by omega) hPn
      · intro a _ b hb
        exact absurd (Finset.mem_sdiff.1 hb).1 (Finset.mem_sdiff.1 hb).2

/-- The contribution of the edge gap, after the lowers and the uppers `upperSet k`. -/
theorem edge_level (hp : p.Prime)
    (hN : (univ.filter (fun x : Elem V E r p s => x.petal = true)).card < p)
    (k : V → Fin r) (Pl : Finset (Elem V E r p s))
    (hPair : ∀ x ∈ Pl, ∀ e (i j : Fin r), x ≠ pair e i j)
    (hup : ∀ w j, (upper w j : Elem V E r p s) ∈ Pl ↔ j = k w)
    (hlow : ∀ w, (lower w (k w) : Elem V E r p s) ∈ Pl)
    (Y : Finset (Elem V E r p s) → ZMod p) :
    ∑ P ∈ Opts left right (r + 1) Pl,
        ((extCount (prec left right) (Forced (r + 1) ∪ P) : ℕ) : ZMod p) * Y P =
      (((Fintype.card E).factorial * (p - 2).factorial ^ Fintype.card E * (p - 1).factorial :
          ℕ) : ZMod p) *
        ∑ _u ∈ univ.filter (fun _ : Unit => Proper left right k),
          Y (pairSet left right k) := by
  have hp2 := hp.two_le
  have hrℓ : r + 1 ≤ r + 2 := by omega
  have hQF : (stickSet ⟨r + 1, by omega⟩ : Finset (Elem V E r p s)) ⊆ Forced (r + 1) := by
    intro x hx
    rw [forced_edge]
    exact Finset.mem_union_left _ hx
  have hQsub : ∀ {P : Finset (Elem V E r p s)},
      (stickSet ⟨r + 1, by omega⟩ : Finset (Elem V E r p s)) ⊆ Forced (r + 1) ∪ P :=
    fun hx => Finset.mem_union_left _ (hQF hx)
  have hstick : ∀ {P : Finset (Elem V E r p s)}, P ⊆ Avail (r + 1) Pl →
      Separated (prec left right) (stickSet ⟨r + 1, by omega⟩)
        ((Forced (r + 1) ∪ P) \ stickSet ⟨r + 1, by omega⟩) := by
    intro P hP
    refine separated_of_gap hrℓ hP hQsub Finset.sdiff_subset fun a ha b _ => ?_
    obtain ⟨a', rfl⟩ := mem_stickSet.1 ha
    exact ⟨not_loc_stick_left _ _ _, not_loc_stick_right _ _ _⟩
  have hStalkF : ∀ e, (edgeStalk e : Finset (Elem V E r p s)) ⊆ Forced (r + 1) := by
    intro e x hx
    rw [forced_edge]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, Finset.mem_univ _, hx⟩)
  refine sum_split_mod _ _ (fun _ => pairSet left right k) ?_ ?_
    (fun P => extCount (prec left right) (Forced (r + 1) ∪ P)) Y _ ?_ ?_
  · intro u hu
    have hprop := (Finset.mem_filter.1 hu).2
    rw [mem_Opts]
    refine ⟨fun x hx => ?_, fun y hy x hxp hxPl hxy => ?_⟩
    · obtain ⟨e, rfl⟩ := mem_pairSet.1 hx
      refine mem_Avail.2 ⟨rfl, fun h => hPair _ h _ _ _ rfl, ?_⟩
      rw [down_pair_ne (hprop e)]
      omega
    · obtain ⟨e, rfl⟩ := mem_pairSet.1 hy
      rw [prec_iff_loc (by rw [up_of_petal hxp]; simp only [down]; split_ifs <;> omega)] at hxy
      cases x with
      | lower w i =>
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd (hlow _) hxPl
        · exact absurd (hlow _) hxPl
      | upper w i =>
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd ((hup _ _).2 rfl) hxPl
        · exact absurd ((hup _ _).2 rfl) hxPl
      | _ => simp [Loc, Elem.petal] at hxy hxp
  · intro u _ u' _ _
    rfl
  · intro u hu
    have hprop := (Finset.mem_filter.1 hu).2
    have hset : (Forced (r + 1) ∪ pairSet left right k : Finset (Elem V E r p s)) =
        univ.biUnion (fun e => edgeStalk e ∪ {pair e (k (left e)) (k (right e))}) ∪
          stickSet ⟨r + 1, by omega⟩ := by
      ext x
      simp only [forced_edge, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_singleton, mem_pairSet]
      constructor
      · rintro ((h | ⟨e, h⟩) | ⟨e, h⟩)
        · exact Or.inr h
        · exact Or.inl ⟨e, Or.inl h⟩
        · exact Or.inl ⟨e, Or.inr h⟩
      · rintro (⟨e, h | h⟩ | h)
        · exact Or.inl (Or.inr ⟨e, h⟩)
        · exact Or.inr ⟨e, h⟩
        · exact Or.inl (Or.inl h)
    have hPA : (pairSet left right k : Finset (Elem V E r p s)) ⊆ Avail (r + 1) Pl := by
      intro x hx
      obtain ⟨e, rfl⟩ := mem_pairSet.1 hx
      refine mem_Avail.2 ⟨rfl, fun h => hPair _ h _ _ _ rfl, ?_⟩
      rw [down_pair_ne (hprop e)]
      omega
    have hblock : ∀ e, (edgeStalk e ∪ {pair e (k (left e)) (k (right e))} :
        Finset (Elem V E r p s)) ⊆ Forced (r + 1) ∪ pairSet left right k := by
      intro e x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · exact Finset.mem_union_left _ (hStalkF e hx)
      · rw [Finset.mem_singleton.1 hx]
        exact Finset.mem_union_right _ (mem_pairSet.2 ⟨e, rfl⟩)
    rw [hset, extCount_blocks_mod hp univ
      (fun e => edgeStalk e ∪ {pair e (k (left e)) (k (right e))}) _ (card_stickSet _)]
    · simp only [extCount_edgeBlock, extCount_stickSet, Finset.prod_const, Finset.card_univ]
      push_cast
      ring
    · intro e _
      rw [Finset.card_union_of_disjoint, card_edgeStalk, Finset.card_singleton]
      · omega
      · rw [Finset.disjoint_singleton_right, mem_edgeStalk]
        simp
    · intro e _ e' _ he
      rw [Finset.disjoint_left]
      intro x hx hx'
      have h1 := edgeOwner_of_mem_edgeBlock hx
      rw [edgeOwner_of_mem_edgeBlock hx'] at h1
      exact he (Option.some_injective _ h1).symm
    · intro e _
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨c, rfl⟩ := mem_stickSet.1 hx'
      exact absurd (edgeOwner_of_mem_edgeBlock hx) (by simp [edgeOwner])
    · intro e _ e' _ he a ha b hb
      refine separated_of_gap hrℓ hPA (hblock e) (hblock e') (fun a ha b hb => ?_) a ha b hb
      exact not_loc_of_edgeOwner he (edgeOwner_of_mem_edgeBlock ha)
        (edgeOwner_of_mem_edgeBlock hb)
    · intro e _ a ha b hb
      refine separated_of_gap hrℓ hPA (hblock e) hQsub (fun a _ b hb => ?_) a ha b hb
      obtain ⟨c, rfl⟩ := mem_stickSet.1 hb
      exact ⟨not_loc_stick_right _ _ _, not_loc_stick_left _ _ _⟩
  · intro P hP hPbad
    obtain ⟨hPA, hPdc⟩ := mem_Opts.1 hP
    have hPpet : ∀ x ∈ P, x.petal = true := fun x hx => petal_of_mem_Opts hP hx
    by_cases hmiss : ∃ e, ∀ i j, (pair e i j : Elem V E r p s) ∉ P
    · obtain ⟨e, he⟩ := hmiss
      have hCS : (edgeStalk e : Finset (Elem V E r p s)) ⊆ Forced (r + 1) ∪ P :=
        fun x hx => Finset.mem_union_left _ (hStalkF e hx)
      refine prime_dvd_extCount_of_stick hp (Q := stickSet ⟨r + 1, by omega⟩) (C := edgeStalk e)
        hQsub ?_ (card_stickSet _) ?_ (hstick hPA) ?_
      · intro x hx
        rw [Finset.mem_sdiff]
        refine ⟨hCS hx, fun h => ?_⟩
        obtain ⟨c, rfl⟩ := mem_stickSet.1 h
        rw [mem_edgeStalk] at hx
        simp at hx
      · rw [card_edgeStalk]
        intro h
        have := Nat.le_of_dvd (by omega) h
        omega
      · refine separated_of_gap hrℓ hPA hCS
          (fun y hy => (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hy).1).1) fun a ha b hb => ?_
        have hbC := (Finset.mem_sdiff.1 hb).2
        have hbS := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hb).1).1
        have key : ∀ h : Loc left right a b ∨ Loc left right b a, False := by
          intro h
          rcases loc_edgeStalk (mem_edgeStalk.1 ha) h with h' | ⟨i, j, rfl⟩
          · exact hbC (mem_edgeStalk.2 h')
          · exact he i j (mem_of_mem_forced_union hbS rfl)
        exact ⟨fun h => key (Or.inl h), fun h => key (Or.inr h)⟩
    · have hall : ∀ e, ∃ ij : Fin r × Fin r, (pair e ij.1 ij.2 : Elem V E r p s) ∈ P := by
        intro e
        by_contra h
        exact hmiss ⟨e, fun i j hij => h ⟨(i, j), hij⟩⟩
      choose ab hab using hall
      have hinj : Function.Injective
          (fun e => (pair e (ab e).1 (ab e).2 : Elem V E r p s)) :=
        fun _ _ h => (Elem.pair.inj h).1
      have hsub : univ.image (fun e => (pair e (ab e).1 (ab e).2 : Elem V E r p s)) ⊆ P := by
        intro x hx
        obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hx
        exact hab e
      have hmP : Fintype.card E ≤ P.card := by
        have := Finset.card_le_card hsub
        rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ] at this
      have hPp : P.card < p := card_lt_of_petals hPpet hN
      have hPm : P.card ≠ Fintype.card E := by
        intro hc
        have hPeq : univ.image (fun e => (pair e (ab e).1 (ab e).2 : Elem V E r p s)) = P :=
          Finset.eq_of_subset_of_card_le hsub
            (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hc])
        have honly : ∀ x ∈ P, ∃ e, x = pair e (ab e).1 (ab e).2 := by
          intro x hx
          rw [← hPeq] at hx
          obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hx
          exact ⟨e, rfl⟩
        have hfst : ∀ e, (ab e).1 = k (left e) := by
          intro e
          by_contra hne
          have hnot : (upper (left e) (ab e).1 : Elem V E r p s) ∉ Pl :=
            fun h => hne ((hup _ _).1 h)
          have := hPdc _ (hab e) _ rfl hnot (prec_of_loc (by simp [Loc]))
          obtain ⟨e', h⟩ := honly _ this
          exact absurd h (by simp)
        have hsnd : ∀ e, (ab e).2 = k (right e) := by
          intro e
          by_contra hne
          have hnot : (upper (right e) (ab e).2 : Elem V E r p s) ∉ Pl :=
            fun h => hne ((hup _ _).1 h)
          have := hPdc _ (hab e) _ rfl hnot (prec_of_loc (by simp [Loc]))
          obtain ⟨e', h⟩ := honly _ this
          exact absurd h (by simp)
        have hprop : ∀ e, k (left e) ≠ k (right e) := by
          intro e h
          have hd := (mem_Avail.1 (hPA (hab e))).2.2
          rw [hfst, hsnd, h, down_pair_same] at hd
          omega
        refine hPbad () (Finset.mem_filter.2 ⟨Finset.mem_univ _, hprop⟩) ?_
        rw [← hPeq]
        ext x
        rw [mem_pairSet, Finset.mem_image]
        constructor
        · rintro ⟨e, rfl⟩
          exact ⟨e, Finset.mem_univ _, by rw [hfst, hsnd]⟩
        · rintro ⟨e, -, rfl⟩
          exact ⟨e, by rw [hfst, hsnd]⟩
      refine prime_dvd_extCount_of_stick hp (Q := stickSet ⟨r + 1, by omega⟩)
        (C := (Forced (r + 1) ∪ P) \ stickSet ⟨r + 1, by omega⟩) hQsub (Finset.Subset.refl _)
        (card_stickSet _) ?_ (hstick hPA) ?_
      · rw [card_forced_union_sdiff hPpet hQF, card_forced_edge_sdiff hp2]
        exact not_dvd_stalks hmP (by omega) hPm
      · intro a _ b hb
        exact absurd (Finset.mem_sdiff.1 hb).1 (Finset.mem_sdiff.1 hb).2

end Levels

end HasseTreedepth
