import HasseGapReconstruction
import Mathlib

namespace HasseFixedCoreCount
open HasseGapReconstruction

variable {V : Type*} [DecidableEq V]

abbrev Core (c : List V) : Set V := {x | x ∈ c}

def coreRank (c : List V) (x : V) : ℕ := c.idxOf x + 1

def countBefore (c l : List V) (x : V) : ℕ :=
  prefixCore (Core c) l (l.idxOf x)

private theorem idx_order_of_pairwise {l : List V} {R : V → V → Prop}
    (h : l.Pairwise R) {a b : V} (ha : a ∈ l) (hb : b ∈ l)
    (hi : l.idxOf a < l.idxOf b) : R a b := by
  let i : Fin l.length := ⟨l.idxOf a, List.idxOf_lt_length_iff.mpr ha⟩
  let j : Fin l.length := ⟨l.idxOf b, List.idxOf_lt_length_iff.mpr hb⟩
  have hi' : i < j := hi
  have hR := List.pairwise_iff_get.mp h i j hi'
  have ei : l.get i = a := List.getElem_idxOf i.isLt
  have ej : l.get j = b := List.getElem_idxOf j.isLt
  rw [ei, ej] at hR
  exact hR

private theorem idx_eq_injective {l : List V} {a b : V}
    (ha : a ∈ l) (hb : b ∈ l) (he : l.idxOf a = l.idxOf b) : a = b := by
  have ha' := List.getElem?_idxOf ha
  have hb' := List.getElem?_idxOf hb
  rw [he] at ha'
  exact Option.some.inj (ha'.symm.trans hb')

private theorem idx_lt_of_key_lt {l : List V} {key : V → ℕ}
    (hs : l.Pairwise (fun a b => key a ≤ key b))
    {a b : V} (ha : a ∈ l) (hb : b ∈ l) (hk : key a < key b) :
    l.idxOf a < l.idxOf b := by
  by_contra! hi
  rcases lt_or_eq_of_le hi with h | h
  · exact (not_le_of_gt hk) (idx_order_of_pairwise hs hb ha h)
  · have e := idx_eq_injective hb ha h
    exact (ne_of_lt hk) (congrArg key e.symm)

private theorem countBefore_eq_of_core_prefix_match
    (c l : List V) (hn : l.Nodup) (hcn : c.Nodup)
    (x : V) (g : ℕ) (hg : g ≤ c.length)
    (h : ∀ y ∈ c, l.idxOf y < l.idxOf x ↔ c.idxOf y < g) :
    countBefore c l x = g := by
  let a := (l.take (l.idxOf x)).filter (fun y => decide (y ∈ Core c))
  let b := c.take g
  have he : a.toFinset = b.toFinset := by
    ext y
    simp only [List.mem_toFinset, a, b, List.mem_filter, decide_eq_true_eq, Core, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hy, hc⟩
      have hl : y ∈ l := List.mem_of_mem_take hy
      exact (List.mem_take_iff_idxOf_lt hc).2 ((h y hc).1 ((List.mem_take_iff_idxOf_lt hl).1 hy))
    · intro hy
      have hc : y ∈ c := List.mem_of_mem_take hy
      have hi := (h y hc).2 ((List.mem_take_iff_idxOf_lt hc).1 hy)
      have hl : y ∈ l := List.idxOf_lt_length_iff.mp (lt_of_lt_of_le hi List.idxOf_le_length)
      exact ⟨(List.mem_take_iff_idxOf_lt hl).2 hi, hc⟩
  have hna : a.Nodup := hn.take.filter _
  have hnb : b.Nodup := hcn.take
  have hc := congrArg Finset.card he
  rw [List.toFinset_card_of_nodup hna, List.toFinset_card_of_nodup hnb] at hc
  change a.length = g
  rw [hc]
  simp [b, Nat.min_eq_left hg]


private theorem countBefore_core (c l : List V) {x : V} (hx : x ∈ c) :
    countBefore c l x = (l.filter (fun y => decide (y ∈ Core c))).idxOf x := by
  induction l with
  | nil => simp [countBefore, prefixCore]
  | cons a l ih =>
    by_cases e : a = x
    · subst a
      simp [countBefore, prefixCore, hx, Core]
    · by_cases ha : a ∈ c
      · simp [countBefore, prefixCore, ha, Core, List.idxOf_cons_ne, e] at ih ⊢
        omega
      · simp [countBefore, prefixCore, ha, Core, List.idxOf_cons_ne, e] at ih ⊢
        exact ih

def bound (c : List V) : ℕ := 2 * c.length + 2

structure Gaps [PartialOrder V] (c : List V) where
  gap : V → ℕ
  blocks : ℕ → List V
  zero_core : ∀ x ∈ c, gap x = 0
  bound_gap : ∀ x ∉ c, gap x ≤ c.length
  sound : ∀ ⦃i x⦄, i < bound c → x ∈ blocks i → slot (Core c) (coreRank c) gap x = i
  distinct : ∀ i < bound c, (blocks i).Nodup
  complete : ∀ x, ∃ i < bound c, x ∈ blocks i
  outside : ∀ i, bound c ≤ i → blocks i = []
  lower : ∀ ⦃x y⦄, x ∉ c → y ∈ c → y < x → coreRank c y ≤ gap x
  upper : ∀ ⦃x y⦄, x ∉ c → y ∈ c → x < y → gap x < coreRank c y

def FixedExt [PartialOrder V] (c : List V) :=
  {l : List V // l.Nodup ∧ (∀ x, x ∈ l) ∧
    l.Pairwise (fun a b => ¬ b < a) ∧ l.filter (fun x => decide (x ∈ Core c)) = c}

private theorem slot_bound {c : List V} {gap : V → ℕ}
    (h : ∀ x ∉ c, gap x ≤ c.length) (x : V) :
    slot (Core c) (coreRank c) gap x < bound c := by
  by_cases hx : x ∈ c
  · have hi := List.idxOf_lt_length_iff.mpr hx
    simp [slot, Core, hx, coreRank, bound]
    omega
  · have hi := h x hx
    simp [slot, Core, hx, bound]
    omega

private theorem core_filter_assemble [PartialOrder V] {c : List V} (hc : c.Nodup)
    (g : Gaps c) :
    (assemble (bound c) g.blocks).filter (fun x => decide (x ∈ Core c)) = c := by
  let l := assemble (bound c) g.blocks
  let f := l.filter (fun x => decide (x ∈ Core c))
  have hs := assemble_sorted (slot (Core c) (coreRank c) g.gap) (bound c) g.blocks g.sound
  have hsort : f.Pairwise (fun x y => c.idxOf x ≤ c.idxOf y) := by
    refine (hs.filter _).imp_of_mem ?_
    intro x y hx hy h
    have hx' : x ∈ c := by simpa using (List.mem_filter.mp hx).2
    have hy' : y ∈ c := by simpa using (List.mem_filter.mp hy).2
    simp [slot, Core, coreRank, hx', hy'] at h
    omega
  have hcsort : c.Pairwise (fun x y => c.idxOf x ≤ c.idxOf y) := by
    rw [List.pairwise_iff_get]
    intro i j hij
    have hi := hc.idxOf_getElem i
    have hj := hc.idxOf_getElem j
    simpa only [List.get_eq_getElem, hi, hj] using (show i.val ≤ j.val from le_of_lt hij)
  refine List.Perm.eq_of_pairwise (fun a b ha hb hab hba => ?_) hsort hcsort ?_
  · have hca : a ∈ c := by simpa using (List.mem_filter.mp ha).2
    exact idx_eq_injective hca hb (le_antisymm hab hba)
  · have hnd : l.Nodup := by
      apply List.nodup_flatMap.mpr
      constructor
      · intro i hi
        exact g.distinct i (List.mem_range.mp hi)
      · rw [List.pairwise_iff_get]
        intro i j hij
        apply List.disjoint_left.mpr
        intro x hxi hxj
        have hi := g.sound (List.mem_range.mp (List.get_mem _ _)) hxi
        have hj := g.sound (List.mem_range.mp (List.get_mem _ _)) hxj
        exact (ne_of_lt (List.pairwise_iff_get.mp List.pairwise_lt_range i j hij)) (hi.symm.trans hj)
    refine List.perm_of_nodup_nodup_toFinset_eq (hnd.filter _) hc ?_
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Core]
    constructor
    · exact And.right
    · intro hx
      obtain ⟨i, hi, hxi⟩ := g.complete x
      exact ⟨List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hxi⟩, hx⟩


def toExtension [PartialOrder V] [Finite V] {c : List V}
    (cn : c.Nodup) (cover : ∀ ⦃a b : V⦄, a ⋖ b → a ∈ c ∨ b ∈ c)
    (core : ∀ ⦃a b : V⦄, a ∈ c → b ∈ c → a < b → coreRank c a < coreRank c b)
    (g : Gaps c) : FixedExt c := by
  have he := hasse_assemble_isLinearExtension (Core c)
    (fun {_ _} h => cover h) (coreRank c) g.gap
    (fun {_ _} ha hb h => core ha hb h)
    (fun {_ _} hx hy h => g.lower hx hy h)
    (fun {_ _} hx hy h => g.upper hx hy h)
    (bound c) g.blocks g.sound g.distinct g.complete
  exact ⟨assemble (bound c) g.blocks, he.1, he.2.1, he.2.2, core_filter_assemble cn g⟩

private def extractGap (c l : List V) (x : V) : ℕ :=
  if x ∈ c then 0 else countBefore c l x

private theorem extractKey [PartialOrder V] {c : List V} (e : FixedExt c) :
    slot (Core c) (coreRank c) (extractGap c e.val) =
      slot (Core c) (fun x => countBefore c e.val x + 1) (countBefore c e.val) := by
  funext x
  by_cases hx : x ∈ c
  · have he := countBefore_core c e.val hx
    rw [e.property.2.2.2] at he
    simp [slot, Core, coreRank, hx, he]
  · simp [slot, Core, extractGap, hx]

def fromExtension [PartialOrder V] {c : List V} (e : FixedExt c) : Gaps c := by
  have hb : ∀ x ∉ c, extractGap c e.val x ≤ c.length := by
    intro x hx
    have hpre := (List.take_prefix (e.val.idxOf x) e.val).filter (fun y => decide (y ∈ Core c))
    have hle := hpre.length_le
    rw [e.property.2.2.2] at hle
    simpa [extractGap, hx, countBefore, prefixCore] using hle
  let key := slot (Core c) (coreRank c) (extractGap c e.val)
  let B := fun i => e.val.filter (fun x => key x == i)
  have hbnd := slot_bound hb
  refine ⟨extractGap c e.val, B, fun x hx => by simp [extractGap, hx], hb,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x _ hx
    have h := (List.mem_filter.mp hx).2
    simpa using h
  · intro i _
    exact e.property.1.filter _
  · intro x
    exact ⟨key x, hbnd x, List.mem_filter.mpr ⟨e.property.2.1 x, by simp⟩⟩
  · intro i hi
    apply List.filter_eq_nil_iff.mpr
    intro x _ hx
    have he : key x = i := by simpa using hx
    exact (not_lt_of_ge hi) (he ▸ hbnd x)
  · intro x y hx hy hxy
    obtain ⟨_, hlow, _⟩ := extension_prefix_slots_allowed (Core c) e.val e.property.2.1 e.property.2.2.1
    have he := countBefore_core c e.val hy
    rw [e.property.2.2.2] at he
    simpa [countBefore, coreRank, extractGap, hx, ← he] using hlow hx hy hxy
  · intro x y hx hy hxy
    obtain ⟨_, _, hupp⟩ := extension_prefix_slots_allowed (Core c) e.val e.property.2.1 e.property.2.2.1
    have he := countBefore_core c e.val hy
    rw [e.property.2.2.2] at he
    simpa [countBefore, coreRank, extractGap, hx, ← he] using hupp hx hy hxy


private theorem gap_extract_assemble [PartialOrder V] [Finite V] {c : List V}
    (cn : c.Nodup) (cover : ∀ ⦃a b : V⦄, a ⋖ b → a ∈ c ∨ b ∈ c)
    (core : ∀ ⦃a b : V⦄, a ∈ c → b ∈ c → a < b → coreRank c a < coreRank c b)
    (g : Gaps c) :
    extractGap c (toExtension cn cover core g).val = g.gap := by
  let e := toExtension cn cover core g
  let key := slot (Core c) (coreRank c) g.gap
  have hs : e.val.Pairwise (fun a b => key a ≤ key b) :=
    assemble_sorted key (bound c) g.blocks g.sound
  funext x
  by_cases hx : x ∈ c
  · simp [extractGap, hx, g.zero_core x hx]
  · simp only [extractGap, hx, ite_false]
    apply countBefore_eq_of_core_prefix_match c e.val e.property.1 cn x (g.gap x) (g.bound_gap x hx)
    intro y hy
    have hkeyx : key x = 2 * g.gap x + 1 := by simp [key, slot, Core, hx]
    have hkeyy : key y = 2 * (c.idxOf y + 1) := by simp [key, slot, Core, coreRank, hy]
    constructor
    · intro h
      have hle := idx_order_of_pairwise hs (e.property.2.1 y) (e.property.2.1 x) h
      rw [hkeyx, hkeyy] at hle
      omega
    · intro h
      apply idx_lt_of_key_lt hs (e.property.2.1 y) (e.property.2.1 x)
      rw [hkeyx, hkeyy]
      omega

theorem Gaps.ext_data [PartialOrder V] {c : List V} {g h : Gaps c}
    (p : g.gap = h.gap) (q : g.blocks = h.blocks) : g = h := by
  cases g; cases h
  cases p; cases q
  rfl

/-- Fixed-core labelled linear extensions are precisely the admissible
ordered labelled gap tuples. The inverses preserve the order in each gap. -/
def fixedCoreEquiv [PartialOrder V] [Finite V] (c : List V)
    (cn : c.Nodup) (cover : ∀ ⦃a b : V⦄, a ⋖ b → a ∈ c ∨ b ∈ c)
    (core : ∀ ⦃a b : V⦄, a ∈ c → b ∈ c → a < b → coreRank c a < coreRank c b) :
    FixedExt c ≃ Gaps c where
  toFun := fromExtension
  invFun := toExtension cn cover core
  left_inv e := by
    apply Subtype.ext
    change assemble (bound c)
      (fun i => e.val.filter (fun x => slot (Core c) (coreRank c) (extractGap c e.val) x == i)) =
        e.val
    rw [extractKey e]
    have hb : prefixCore (Core c) e.val e.val.length = c.length := by
      simp only [prefixCore, List.take_length, e.property.2.2.2]
    unfold bound
    rw [← hb]
    exact reconstruct_prefix_slots (Core c) e.val e.property.1
  right_inv g := by
    have hg := gap_extract_assemble cn cover core g
    apply Gaps.ext_data hg
    funext i
    by_cases hi : i < bound c
    · change (assemble (bound c) g.blocks).filter (fun x =>
        slot (Core c) (coreRank c) (extractGap c (toExtension cn cover core g).val) x == i) =
        g.blocks i
      rw [hg]
      exact recover_block (slot (Core c) (coreRank c) g.gap) (bound c) g.blocks g.sound hi
    · rw [(fromExtension (toExtension cn cover core g)).outside i (Nat.le_of_not_gt hi),
        g.outside i (Nat.le_of_not_gt hi)]


/-- The even slot of a core vertex is forced to be its singleton, so
the only free list data are the ordered outsider lists in the odd slots. -/
theorem Gaps.core_slot [PartialOrder V] {c : List V} (g : Gaps c)
    {x : V} (hx : x ∈ c) : g.blocks (2 * coreRank c x) = [x] := by
  let i := 2 * coreRank c x
  have hk : slot (Core c) (coreRank c) g.gap x = i := by simp [slot, Core, hx, i]
  have hi : i < bound c := hk ▸ slot_bound g.bound_gap x
  have hmem : x ∈ g.blocks i := by
    obtain ⟨j, hj, hmem⟩ := g.complete x
    have he := g.sound hj hmem
    rw [hk] at he
    exact he.symm ▸ hmem
  have unique_mem : ∀ y ∈ g.blocks i, y = x := by
    intro y hy
    have hkey := g.sound hi hy
    by_cases hyc : y ∈ c
    · simp [slot, Core, hyc, coreRank, i] at hkey
      exact idx_eq_injective hyc hx (by omega)
    · simp [slot, Core, hyc, i] at hkey
      omega
  have hn := g.distinct i hi
  generalize hL : g.blocks i = L at hmem hn unique_mem
  change L = [x]
  cases L with
  | nil => simp at hmem
  | cons a L =>
    have ea := unique_mem a List.mem_cons_self
    subst a
    rw [List.nodup_cons] at hn
    have hnil : L = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y hy
      have ey := unique_mem y (List.mem_cons_of_mem _ hy)
      exact hn.1 (ey ▸ hy)
    rw [hnil]

/-- Odd slots contain exactly the outside labels assigned to their gap. -/
theorem Gaps.outside_slot_iff [PartialOrder V] {c : List V} (g : Gaps c)
    {i : ℕ} (hi : i ≤ c.length) (x : V) :
    x ∈ g.blocks (2*i+1) ↔ x ∉ c ∧ g.gap x = i := by
  constructor
  · intro hx
    have hb : 2*i+1 < bound c := by unfold bound; omega
    have hs := g.sound hb hx
    by_cases hxc : x ∈ c
    · simp [slot, Core, hxc] at hs
      omega
    · simp [slot, Core, hxc] at hs
      exact ⟨hxc, by omega⟩
  · rintro ⟨hx, he⟩
    obtain ⟨j, hj, hmem⟩ := g.complete x
    have hkey := g.sound hj hmem
    simp [slot, Core, hx, he] at hkey
    exact hkey.symm ▸ hmem

#print axioms Gaps.core_slot
#print axioms Gaps.outside_slot_iff

/-- A presentation of the same bijection using the ordinary no-inversions
definition of the fixed core linear extension. -/
def fixedCoreListEquiv [PartialOrder V] [Finite V] (c : List V)
    (cn : c.Nodup) (cover : ∀ ⦃a b : V⦄, a ⋖ b → a ∈ c ∨ b ∈ c)
    (core : c.Pairwise (fun a b => ¬ b < a)) : FixedExt c ≃ Gaps c :=
  fixedCoreEquiv c cn (fun {_ _} h => cover h) (by
    intro a b ha hb hab
    unfold coreRank
    apply Nat.add_lt_add_right
    by_contra! h
    rcases lt_or_eq_of_le h with h | h
    · exact (idx_order_of_pairwise core hb ha h) hab
    · exact (ne_of_lt hab) (idx_eq_injective hb ha h).symm)

#print axioms fixedCoreListEquiv
#print axioms fixedCoreEquiv
#print axioms fromExtension
#print axioms core_filter_assemble
#print axioms countBefore_eq_of_core_prefix_match
end HasseFixedCoreCount
