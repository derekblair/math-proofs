import Mathlib.Data.List.Permutation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.OrderDual
import Mathlib.Data.Finset.Powerset

/-!
# Linear extensions of a finite subposet, as lists

For a finite subset `C` of a poset `Q`, `listExts C` is the finset of linear extensions of the
subposet `C`, written as lists: the orderings of `C`, without repetition, in which no element
is preceded by an element above it. `extCount C` is their number, `L(C)` in [BFT95, §3].

* `cons_mem_listExts`: a list `w :: l` is a linear extension of `C` iff `w` is a minimal
  element of `C` and `l` is a linear extension of `C \ {w}`.
* `card_filter_listExts`: counting linear extensions by their first element.
* `extCount_eq_sum`, `extCount_pos`: `L(C) = ∑_{w minimal} L(C \ {w})`, and `L(C) ≥ 1`.
* `card_filter_listExts_toDual`: reversing a list turns the linear extensions of `C` into
  those of `C` in the dual order.
* `card_filter_listExts_split`: splitting at `y ∈ C`. The linear extensions of `C` are the
  lists `l₁ ++ y :: l₂` with `l₁` a linear extension of a split `S` (`splits`: a set below
  which `C` is closed, containing every element below `y` and not `y`) and `l₂` one of
  `C \ (S ∪ {y})`. The splits are closed under `∩` and `∪`.
-/

namespace PosetSharedMiddle

open Finset OrderDual

variable {Q : Type*} [PartialOrder Q] [DecidableEq Q] [DecidableLT Q]

/-- The linear extensions of the subposet `C` of `Q`, as lists: the orderings of `C` in which
no element is preceded by an element above it. -/
noncomputable def listExts (C : Finset Q) : Finset (List Q) :=
  {l ∈ C.toList.permutations.toFinset | l.Pairwise fun a b => ¬ b < a}

/-- The number of linear extensions of the subposet `C`, `L(C)` in [BFT95, §3]. -/
noncomputable def extCount (C : Finset Q) : ℕ := #(listExts C)

/-- The minimal elements of `C`. -/
def minElts (C : Finset Q) : Finset Q := {w ∈ C | ∀ u ∈ C, ¬ u < w}

theorem mem_listExts {C : Finset Q} {l : List Q} :
    l ∈ listExts C ↔ l.Nodup ∧ (∀ a, a ∈ l ↔ a ∈ C) ∧ l.Pairwise fun a b => ¬ b < a := by
  rw [listExts, mem_filter, List.mem_toFinset, List.mem_permutations]
  constructor
  · rintro ⟨hp, hl⟩
    exact ⟨hp.nodup_iff.2 C.nodup_toList, fun a => by rw [hp.mem_iff, mem_toList], hl⟩
  · rintro ⟨hn, hm, hl⟩
    exact ⟨(List.perm_ext_iff_of_nodup hn C.nodup_toList).2 fun a => by rw [hm, mem_toList], hl⟩

omit [DecidableEq Q] in
theorem mem_minElts {C : Finset Q} {w : Q} : w ∈ minElts C ↔ w ∈ C ∧ ∀ u ∈ C, ¬ u < w := by
  rw [minElts, mem_filter]

omit [DecidableEq Q] in
theorem minElts_subset (C : Finset Q) : minElts C ⊆ C := filter_subset _ _

omit [DecidableEq Q] in
/-- A nonempty finite poset has a minimal element. -/
theorem minElts_nonempty {C : Finset Q} (hC : C.Nonempty) : (minElts C).Nonempty := by
  obtain ⟨m, hm⟩ := C.exists_minimal hC
  exact ⟨m, mem_minElts.2 ⟨hm.1, fun u hu hum => (hm.2 hu hum.le).not_gt hum⟩⟩

theorem cons_mem_listExts {C : Finset Q} {w : Q} {l : List Q} :
    w :: l ∈ listExts C ↔ w ∈ minElts C ∧ l ∈ listExts (C.erase w) := by
  simp only [mem_listExts, mem_minElts, List.nodup_cons, List.mem_cons, List.pairwise_cons,
    mem_erase]
  constructor
  · rintro ⟨⟨hw, hn⟩, hm, hl, hp⟩
    refine ⟨⟨(hm w).1 (Or.inl rfl), fun u hu => ?_⟩, hn, fun a => ⟨fun ha => ?_, ?_⟩, hp⟩
    · rcases (hm u).2 hu with rfl | hu'
      · exact lt_irrefl _
      · exact hl u hu'
    · exact ⟨fun h => hw (h ▸ ha), (hm a).1 (Or.inr ha)⟩
    · rintro ⟨hne, ha⟩
      exact ((hm a).2 ha).resolve_left hne
  · rintro ⟨⟨hwC, hmin⟩, hn, hm, hp⟩
    refine ⟨⟨fun hw => ((hm w).1 hw).1 rfl, hn⟩, fun a => ⟨?_, fun ha => ?_⟩,
      fun a ha => hmin a ((hm a).1 ha).2, hp⟩
    · rintro (rfl | ha)
      · exact hwC
      · exact ((hm a).1 ha).2
    · by_cases h : a = w
      · exact Or.inl h
      · exact Or.inr ((hm a).2 ⟨h, ha⟩)

theorem listExts_empty : listExts (∅ : Finset Q) = {[]} := by
  ext l
  simp only [mem_listExts, mem_singleton]
  constructor
  · rintro ⟨-, hm, -⟩
    exact List.eq_nil_iff_forall_not_mem.2 fun a ha => by simpa using (hm a).1 ha
  · rintro rfl
    simp

@[simp] theorem extCount_empty : extCount (∅ : Finset Q) = 1 := by
  rw [extCount, listExts_empty, card_singleton]

/-- **Counting linear extensions by their first element.** For nonempty `C`, the linear
extensions of `C` with a property `p` are the lists `w :: l` with `w` minimal in `C`, `l` a
linear extension of `C \ {w}` and `p (w :: l)`. -/
theorem card_filter_listExts {C : Finset Q} (hC : C.Nonempty) (p : List Q → Prop)
    [DecidablePred p] :
    #{l ∈ listExts C | p l} = ∑ w ∈ minElts C, #{l ∈ listExts (C.erase w) | p (w :: l)} := by
  have hset : {l ∈ listExts C | p l} = (minElts C).biUnion fun w =>
      ({l ∈ listExts (C.erase w) | p (w :: l)}).map ⟨List.cons w, List.cons_injective⟩ := by
    ext l
    simp only [mem_filter, mem_biUnion, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hl, hp⟩
      obtain ⟨a, ha⟩ := hC
      cases l with
      | nil => exact absurd ((mem_listExts.1 hl).2.1 a |>.2 ha) List.not_mem_nil
      | cons w l =>
        obtain ⟨hw, hl'⟩ := cons_mem_listExts.1 hl
        exact ⟨w, hw, l, ⟨hl', hp⟩, rfl⟩
    · rintro ⟨w, hw, l', ⟨hl', hp⟩, rfl⟩
      exact ⟨cons_mem_listExts.2 ⟨hw, hl'⟩, hp⟩
  rw [hset, card_biUnion]
  · exact sum_congr rfl fun _ _ => card_map _
  · intro w _ w' _ hne
    simp only [Function.onFun, disjoint_left, mem_map, Function.Embedding.coeFn_mk]
    rintro _ ⟨l, -, rfl⟩ ⟨l', -, h⟩
    exact hne (List.cons_eq_cons.1 h).1.symm

/-- `L(C) = ∑_{w minimal in C} L(C \ {w})` for nonempty `C`. -/
theorem extCount_eq_sum {C : Finset Q} (hC : C.Nonempty) :
    extCount C = ∑ w ∈ minElts C, extCount (C.erase w) := by
  simpa [extCount] using card_filter_listExts hC fun _ => True

/-- Every finite poset has a linear extension. -/
theorem extCount_pos (C : Finset Q) : 0 < extCount C := by
  induction C using Finset.strongInduction with
  | H C ih =>
    rcases C.eq_empty_or_nonempty with rfl | hC
    · rw [extCount_empty]
      exact one_pos
    · obtain ⟨w, hw⟩ := minElts_nonempty hC
      rw [extCount_eq_sum hC]
      exact (ih _ (erase_ssubset (minElts_subset C hw))).trans_le
        (single_le_sum (f := fun w => extCount (C.erase w)) (fun _ _ => Nat.zero_le _) hw)

/-! ### Reversal and the dual order -/

theorem reverse_mem_listExts_toDual {C : Finset Q} {l : List Q} :
    (l.map toDual).reverse ∈ listExts (C.map toDual.toEmbedding) ↔ l ∈ listExts C := by
  simp only [mem_listExts, List.nodup_reverse, List.nodup_map_iff toDual.injective,
    List.mem_reverse, List.pairwise_reverse, List.pairwise_map, toDual_lt_toDual, mem_map_equiv]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor
  · intro h a
    simpa using h (toDual a)
  · intro h a
    rw [List.mem_map]
    constructor
    · rintro ⟨b, hb, rfl⟩
      simpa using (h b).1 hb
    · intro hb
      exact ⟨ofDual a, (h _).2 hb, rfl⟩

/-- Reversing a list is a bijection between the linear extensions of `C` and those of `C` in
the dual order. -/
theorem card_filter_listExts_toDual (C : Finset Q) (p : List Q → Prop) [DecidablePred p] :
    #{l ∈ listExts (C.map toDual.toEmbedding) | p (l.map ofDual).reverse} =
      #{l ∈ listExts C | p l} := by
  refine card_nbij' (fun l => (l.map ofDual).reverse) (fun l => (l.map toDual).reverse)
    ?_ ?_ ?_ ?_
  · intro l hl
    rw [mem_coe, mem_filter] at hl ⊢
    refine ⟨reverse_mem_listExts_toDual.1 ?_, hl.2⟩
    simpa [List.map_reverse, List.map_map] using hl.1
  · intro l hl
    rw [mem_coe, mem_filter] at hl ⊢
    refine ⟨reverse_mem_listExts_toDual.2 hl.1, ?_⟩
    simpa [List.map_reverse, List.map_map] using hl.2
  · intro l _
    simp [List.map_reverse, List.map_map]
  · intro l _
    simp [List.map_reverse, List.map_map]

/-! ### Splitting at an element -/

/-- The splits of `C` at `y`: the sets `S ⊆ C \ {y}`, closed downward in `C`, that contain
every element of `C` below `y`. They are the sets of elements before `y` in the linear
extensions of `C`. -/
def splits (C : Finset Q) (y : Q) : Finset (Finset Q) :=
  {S ∈ (C.erase y).powerset | (∀ a ∈ S, ∀ b ∈ C, b < a → b ∈ S) ∧ ∀ b ∈ C, b < y → b ∈ S}

theorem mem_splits {C : Finset Q} {y : Q} {S : Finset Q} :
    S ∈ splits C y ↔
      S ⊆ C.erase y ∧ (∀ a ∈ S, ∀ b ∈ C, b < a → b ∈ S) ∧ ∀ b ∈ C, b < y → b ∈ S := by
  rw [splits, mem_filter, mem_powerset]

omit [PartialOrder Q] [DecidableLT Q] in
theorem take_append_cons_drop {l : List Q} {y : Q} (hy : y ∈ l) :
    l.take (l.idxOf y) ++ y :: l.drop (l.idxOf y + 1) = l := by
  have hlt : l.idxOf y < l.length := List.idxOf_lt_length_iff.2 hy
  conv_rhs => rw [← List.take_append_drop (l.idxOf y) l]
  rw [List.drop_eq_getElem_cons hlt, List.getElem_idxOf hlt]

omit [PartialOrder Q] [DecidableLT Q] in
theorem idxOf_append_cons {l₁ l₂ : List Q} {y : Q} (hy : y ∉ l₁) :
    (l₁ ++ y :: l₂).idxOf y = l₁.length := by
  rw [List.idxOf_append_of_notMem hy, List.idxOf_cons_self, add_zero]

/-- The two halves of a linear extension split at `y`. -/
theorem split_mem_of_mem {C : Finset Q} {y : Q} {l₁ l₂ : List Q}
    (hl : l₁ ++ y :: l₂ ∈ listExts C) :
    l₁.toFinset ∈ splits C y ∧ l₁ ∈ listExts l₁.toFinset ∧
      l₂ ∈ listExts ((C \ l₁.toFinset).erase y) := by
  obtain ⟨hn, hm, hp⟩ := mem_listExts.1 hl
  rw [List.nodup_append, List.nodup_cons] at hn
  obtain ⟨hn1, ⟨hy2, hn2⟩, hdisj⟩ := hn
  rw [List.pairwise_append, List.pairwise_cons] at hp
  obtain ⟨hp1, ⟨hy2', hp2⟩, hcross⟩ := hp
  have hy1 : y ∉ l₁ := fun h => hdisj y h y List.mem_cons_self rfl
  have hmem : ∀ a, a ∈ C ↔ a ∈ l₁ ∨ a = y ∨ a ∈ l₂ := fun a => by
    rw [← hm a, List.mem_append, List.mem_cons]
  refine ⟨mem_splits.2 ⟨?_, ?_, ?_⟩, mem_listExts.2 ⟨hn1, fun a => List.mem_toFinset.symm, hp1⟩,
    mem_listExts.2 ⟨hn2, fun a => ?_, hp2⟩⟩
  · intro a ha
    rw [List.mem_toFinset] at ha
    exact mem_erase.2 ⟨fun h => hy1 (h ▸ ha), (hmem a).2 (Or.inl ha)⟩
  · intro a ha b hb hba
    rw [List.mem_toFinset] at ha ⊢
    rcases (hmem b).1 hb with h | rfl | h
    · exact h
    · exact absurd hba (hcross a ha _ List.mem_cons_self)
    · exact absurd hba (hcross a ha b (List.mem_cons_of_mem _ h))
  · intro b hb hby
    rw [List.mem_toFinset]
    rcases (hmem b).1 hb with h | rfl | h
    · exact h
    · exact absurd hby (lt_irrefl _)
    · exact absurd hby (hy2' b h)
  · rw [mem_erase, mem_sdiff, List.mem_toFinset, hmem]
    constructor
    · intro ha
      exact ⟨fun h => hy2 (h ▸ ha), Or.inr (Or.inr ha),
        fun h => hdisj a h a (List.mem_cons_of_mem _ ha) rfl⟩
    · rintro ⟨hay, h | h | h, hn⟩
      · exact absurd h hn
      · exact absurd h hay
      · exact h

/-- Gluing a linear extension of a split `S`, then `y`, then a linear extension of the rest. -/
theorem append_mem_listExts {C : Finset Q} {y : Q} (hy : y ∈ C) {S : Finset Q}
    (hS : S ∈ splits C y) {l₁ l₂ : List Q} (h₁ : l₁ ∈ listExts S)
    (h₂ : l₂ ∈ listExts ((C \ S).erase y)) : l₁ ++ y :: l₂ ∈ listExts C := by
  obtain ⟨hSC, hdown, hbelow⟩ := mem_splits.1 hS
  obtain ⟨hn1, hm1, hp1⟩ := mem_listExts.1 h₁
  obtain ⟨hn2, hm2, hp2⟩ := mem_listExts.1 h₂
  have hyS : y ∉ S := fun h => (mem_erase.1 (hSC h)).1 rfl
  simp only [mem_erase, mem_sdiff] at hm2
  refine mem_listExts.2 ⟨?_, fun a => ?_, ?_⟩
  · rw [List.nodup_append, List.nodup_cons]
    refine ⟨hn1, ⟨fun h => ((hm2 y).1 h).1 rfl, hn2⟩, fun a ha b hb hab => ?_⟩
    subst hab
    rw [hm1] at ha
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hyS ha
    · exact ((hm2 a).1 hb).2.2 ha
  · rw [List.mem_append, List.mem_cons, hm1, hm2]
    constructor
    · rintro (h | rfl | h)
      · exact (mem_erase.1 (hSC h)).2
      · exact hy
      · exact h.2.1
    · intro ha
      by_cases haS : a ∈ S
      · exact Or.inl haS
      · by_cases hay : a = y
        · exact Or.inr (Or.inl hay)
        · exact Or.inr (Or.inr ⟨hay, ha, haS⟩)
  · rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨hp1, ⟨fun b hb hby => ?_, hp2⟩, fun a ha b hb hba => ?_⟩
    · obtain ⟨-, hbC, hbS⟩ := (hm2 b).1 hb
      exact hbS (hbelow b hbC hby)
    · rw [hm1] at ha
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hyS (hdown a ha _ hy hba)
      · obtain ⟨-, hbC, hbS⟩ := (hm2 b).1 hb
        exact hbS (hdown a ha b hbC hba)

/-- **Splitting linear extensions at `y`.** For `y ∈ C`, the linear extensions of `C` are the
lists `l₁ ++ y :: l₂`, with `l₁` a linear extension of a split `S` and `l₂` one of
`C \ (S ∪ {y})`; counted with a property of `(l₁, l₂)`. -/
theorem card_filter_listExts_split {C : Finset Q} {y : Q} (hy : y ∈ C)
    (P : List Q → List Q → Prop) [∀ l₁ l₂, Decidable (P l₁ l₂)] :
    #{l ∈ listExts C | P (l.take (l.idxOf y)) (l.drop (l.idxOf y + 1))} =
      ∑ S ∈ splits C y, #{p ∈ listExts S ×ˢ listExts ((C \ S).erase y) | P p.1 p.2} := by
  rw [← card_sigma]
  have hy1 : ∀ {S : Finset Q} {l₁ : List Q}, S ∈ splits C y → l₁ ∈ listExts S → y ∉ l₁ :=
    fun hS h₁ h => (mem_erase.1 ((mem_splits.1 hS).1 (((mem_listExts.1 h₁).2.1 y).1 h))).1 rfl
  refine card_nbij' (fun l => ⟨(l.take (l.idxOf y)).toFinset,
      (l.take (l.idxOf y), l.drop (l.idxOf y + 1))⟩) (fun p => p.2.1 ++ y :: p.2.2)
    ?_ ?_ ?_ ?_
  · intro l hl
    rw [mem_coe, mem_filter] at hl
    obtain ⟨hl, hP⟩ := hl
    have hyl : y ∈ l := ((mem_listExts.1 hl).2.1 y).2 hy
    rw [← take_append_cons_drop hyl] at hl
    obtain ⟨hS, h1, h2⟩ := split_mem_of_mem hl
    simp only [mem_coe, mem_sigma, mem_filter, mem_product]
    exact ⟨hS, ⟨h1, h2⟩, hP⟩
  · rintro ⟨S, l₁, l₂⟩ hp
    simp only [mem_coe, mem_sigma, mem_filter, mem_product] at hp
    obtain ⟨hS, ⟨h1, h2⟩, hP⟩ := hp
    rw [mem_coe, mem_filter, idxOf_append_cons (hy1 hS h1)]
    refine ⟨append_mem_listExts hy hS h1 h2, ?_⟩
    simpa using hP
  · intro l hl
    rw [mem_coe, mem_filter] at hl
    exact take_append_cons_drop (((mem_listExts.1 hl.1).2.1 y).2 hy)
  · rintro ⟨S, l₁, l₂⟩ hp
    simp only [mem_coe, mem_sigma, mem_filter, mem_product] at hp
    obtain ⟨hS, ⟨h1, -⟩, -⟩ := hp
    have hS' : l₁.toFinset = S := by
      ext a
      rw [List.mem_toFinset, (mem_listExts.1 h1).2.1]
    simp only [idxOf_append_cons (hy1 hS h1)]
    simp [hS']

/-- The splits are closed under intersection. -/
theorem inter_mem_splits {C : Finset Q} {y : Q} {S S' : Finset Q} (hS : S ∈ splits C y)
    (hS' : S' ∈ splits C y) : S ∩ S' ∈ splits C y := by
  obtain ⟨h1, h2, h3⟩ := mem_splits.1 hS
  obtain ⟨h1', h2', h3'⟩ := mem_splits.1 hS'
  refine mem_splits.2 ⟨inter_subset_left.trans h1, fun a ha b hb hba => ?_,
    fun b hb hby => mem_inter.2 ⟨h3 b hb hby, h3' b hb hby⟩⟩
  rw [mem_inter] at ha ⊢
  exact ⟨h2 a ha.1 b hb hba, h2' a ha.2 b hb hba⟩

/-- The splits are closed under union. -/
theorem union_mem_splits {C : Finset Q} {y : Q} {S S' : Finset Q} (hS : S ∈ splits C y)
    (hS' : S' ∈ splits C y) : S ∪ S' ∈ splits C y := by
  obtain ⟨h1, h2, h3⟩ := mem_splits.1 hS
  obtain ⟨h1', h2', h3'⟩ := mem_splits.1 hS'
  refine mem_splits.2 ⟨union_subset h1 h1', fun a ha b hb hba => ?_,
    fun b hb hby => mem_union_left _ (h3 b hb hby)⟩
  rw [mem_union] at ha ⊢
  exact ha.imp (fun ha => h2 a ha b hb hba) fun ha => h2' a ha b hb hba

end PosetSharedMiddle
