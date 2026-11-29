import Mathlib

namespace HasseGapReconstruction

open Set

def slot {V : Type*} (H : Set V) [DecidablePred (· ∈ H)]
    (coreRank gap : V → ℕ) (x : V) : ℕ :=
  if x ∈ H then 2 * coreRank x else 2 * gap x + 1

theorem slot_strict {V : Type*} [PartialOrder V] [Finite V]
    (H : Set V) [DecidablePred (· ∈ H)]
    (hcover : ∀ ⦃u v : V⦄, u ⋖ v → u ∈ H ∨ v ∈ H)
    (coreRank gap : V → ℕ)
    (core : ∀ ⦃a b : V⦄, a ∈ H → b ∈ H → a < b → coreRank a < coreRank b)
    (lower : ∀ ⦃x c : V⦄, x ∉ H → c ∈ H → c < x → coreRank c ≤ gap x)
    (upper : ∀ ⦃x c : V⦄, x ∉ H → c ∈ H → x < c → gap x < coreRank c)
    {a b : V} (hab : a < b) : slot H coreRank gap a < slot H coreRank gap b := by
  by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;> simp only [slot, ha, hb, ite_true, ite_false]
  · have := core ha hb hab
    omega
  · have := lower hb ha hab
    omega
  · have := upper ha hb hab
    omega
  · obtain ⟨c, hac, hcb⟩ := exists_covBy_le_of_lt hab
    have hc : c ∈ H := (hcover hac).resolve_left ha
    have hne : c ≠ b := by
      intro e
      exact hb (e ▸ hc)
    have h₁ := upper ha hc hac.lt
    have h₂ := lower hb hc (lt_of_le_of_ne hcb hne)
    omega

/-- Concatenate blocks in increasing slot order. -/
def assemble {V : Type*} (N : ℕ) (B : ℕ → List V) : List V :=
  (List.range N).flatMap B

/-- The assembled label sequence is nondecreasing in slot order. -/
theorem assemble_sorted {V : Type*}
    (key : V → ℕ) (N : ℕ) (B : ℕ → List V)
    (sound : ∀ ⦃i x⦄, i < N → x ∈ B i → key x = i) :
    (assemble N B).Pairwise (fun a b => key a ≤ key b) := by
  change ((List.range N).map B).flatten.Pairwise (fun a b => key a ≤ key b)
  rw [List.pairwise_flatten]
  constructor
  · intro l hl
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    rw [List.pairwise_iff_get]
    intro a b _
    rw [sound (List.mem_range.mp hi) (List.get_mem _ _),
      sound (List.mem_range.mp hi) (List.get_mem _ _)]
  · rw [List.pairwise_map, List.pairwise_iff_get]
    intro i j hij a ha b hb
    rw [sound (List.mem_range.mp (List.get_mem _ _)) ha,
      sound (List.mem_range.mp (List.get_mem _ _)) hb]
    exact le_of_lt (List.pairwise_iff_get.mp List.pairwise_lt_range i j hij)

/-- The concatenation is a full, repetition-free linear extension.  A core
vertex has even slot 2r; gap g (after core position g) has odd slot 2g+1. -/
theorem assemble_isLinearExtension {V : Type*} [PartialOrder V]
    (key : V → ℕ) (N : ℕ) (B : ℕ → List V)
    (strict : ∀ ⦃a b : V⦄, a < b → key a < key b)
    (sound : ∀ ⦃i x⦄, i < N → x ∈ B i → key x = i)
    (distinct : ∀ i < N, (B i).Nodup)
    (complete : ∀ x, ∃ i < N, x ∈ B i) :
    (assemble N B).Nodup ∧ (∀ x, x ∈ assemble N B) ∧
      (assemble N B).Pairwise (fun a b => ¬ b < a) := by
  constructor
  · apply List.nodup_flatMap.mpr
    constructor
    · intro i hi
      exact distinct i (List.mem_range.mp hi)
    · have hp := List.pairwise_lt_range (n := N)
      -- Membership guards ensure both blocks are within the range.
      have hp' : (List.range N).Pairwise
          (fun i j => i < N ∧ j < N ∧ i < j) := by
        rw [List.pairwise_iff_get] at hp ⊢
        intro i j hij
        exact ⟨List.mem_range.mp (List.get_mem _ _), List.mem_range.mp (List.get_mem _ _),
          hp i j hij⟩
      exact hp'.imp (fun ⟨hi, hj, hij⟩ => List.disjoint_left.mpr (fun _ hx hy => by
        have h₁ := sound hi hx
        have h₂ := sound hj hy
        omega))
  constructor
  · intro x
    obtain ⟨i, hi, hx⟩ := complete x
    exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hx⟩
  · have sorted := assemble_sorted key N B sound
    exact sorted.imp (fun h h' => (not_lt_of_ge h) (strict h'))

theorem hasse_assemble_isLinearExtension {V : Type*} [PartialOrder V] [Finite V]
    (H : Set V) [DecidablePred (· ∈ H)]
    (hcover : ∀ ⦃u v : V⦄, u ⋖ v → u ∈ H ∨ v ∈ H)
    (coreRank gap : V → ℕ)
    (core : ∀ ⦃a b : V⦄, a ∈ H → b ∈ H → a < b → coreRank a < coreRank b)
    (lower : ∀ ⦃x c : V⦄, x ∉ H → c ∈ H → c < x → coreRank c ≤ gap x)
    (upper : ∀ ⦃x c : V⦄, x ∉ H → c ∈ H → x < c → gap x < coreRank c)
    (N : ℕ) (B : ℕ → List V)
    (sound : ∀ ⦃i x⦄, i < N → x ∈ B i → slot H coreRank gap x = i)
    (distinct : ∀ i < N, (B i).Nodup)
    (complete : ∀ x, ∃ i < N, x ∈ B i) :
    (assemble N B).Nodup ∧ (∀ x, x ∈ assemble N B) ∧
      (assemble N B).Pairwise (fun a b => ¬ b < a) :=
  assemble_isLinearExtension _ _ _ (fun {_ _} h => slot_strict H hcover coreRank gap core lower upper h)
    sound distinct complete


private theorem filter_flatMap_eq_nil_of_not_mem {V : Type*}
    (key : V → ℕ) (B : ℕ → List V) (I : List ℕ) (j : ℕ)
    (sound : ∀ ⦃i x⦄, i ∈ I → x ∈ B i → key x = i) (hj : j ∉ I) :
    (I.flatMap B).filter (fun x => key x == j) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨hm, he⟩ := List.mem_filter.mp hx
  obtain ⟨i, hi, hxi⟩ := List.mem_flatMap.mp hm
  have e : key x = j := by simpa using he
  exact hj ((e.symm.trans (sound hi hxi)) ▸ hi)

private theorem filter_flatMap_eq_of_mem {V : Type*}
    (key : V → ℕ) (B : ℕ → List V) (I : List ℕ) (j : ℕ)
    (nd : I.Nodup)
    (sound : ∀ ⦃i x⦄, i ∈ I → x ∈ B i → key x = i) (hj : j ∈ I) :
    (I.flatMap B).filter (fun x => key x == j) = B j := by
  induction I with
  | nil => simp at hj
  | cons i I ih =>
    rw [List.nodup_cons] at nd
    have ht : ∀ ⦃k x⦄, k ∈ I → x ∈ B k → key x = k :=
      fun {_ _} hk hx => sound (List.mem_cons_of_mem _ hk) hx
    rw [List.flatMap_cons, List.filter_append]
    by_cases e : i = j
    · subst i
      rw [filter_flatMap_eq_nil_of_not_mem key B I j ht nd.1, List.append_nil]
      exact List.filter_eq_self.mpr (fun x hx => by simpa using sound List.mem_cons_self hx)
    · have hhd : (B i).filter (fun x => key x == j) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        simpa [sound List.mem_cons_self hx] using e
      rw [hhd, List.nil_append]
      exact ih nd.2 (fun {k x} hk hx => ht hk hx)
        ((List.mem_cons.mp hj).resolve_left (Ne.symm e))

/-- Recover any ordered block from its concatenation by filtering its slot. -/
theorem recover_block {V : Type*}
    (key : V → ℕ) (N : ℕ) (B : ℕ → List V)
    (sound : ∀ ⦃i x⦄, i < N → x ∈ B i → key x = i)
    {i : ℕ} (hi : i < N) :
    (assemble N B).filter (fun x => key x == i) = B i :=
  filter_flatMap_eq_of_mem key B _ _ List.nodup_range
    (fun {_ _} hk hx => sound (List.mem_range.mp hk) hx) (List.mem_range.mpr hi)

/-- At fixed core ranks and gap assignments, the concatenation determines
every ordered list of labels (including the ordering inside each gap). -/
theorem assemble_injective_on_blocks {V : Type*}
    (key : V → ℕ) (N : ℕ) (B C : ℕ → List V)
    (b : ∀ ⦃i x⦄, i < N → x ∈ B i → key x = i)
    (c : ∀ ⦃i x⦄, i < N → x ∈ C i → key x = i)
    (e : assemble N B = assemble N C) {i : ℕ} (hi : i < N) :
    B i = C i := by
  rw [← recover_block key N B b hi, ← recover_block key N C c hi, e]


private theorem sorted_eq_of_filters {V : Type*} (key : V → ℕ)
    (l r : List V) (hl : l.Pairwise (fun a b => key a ≤ key b))
    (hr : r.Pairwise (fun a b => key a ≤ key b))
    (hf : ∀ i : ℕ, l.filter (fun x => key x == i) = r.filter (fun x => key x == i)) :
    l = r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons b r =>
      have e := hf (key b)
      simp at e
  | cons a l ih =>
    cases r with
    | nil =>
      have e := hf (key a)
      simp at e
    | cons b r =>
      rw [List.pairwise_cons] at hl hr
      have reuse : ∀ (x : V) (ls rs : List V),
          (∀ i : ℕ, ls.filter (fun x => key x == i) = rs.filter (fun x => key x == i)) →
          x ∈ ls → x ∈ rs := by
        intro x ls rs h xmem
        have hm : x ∈ ls.filter (fun y => key y == key x) :=
          List.mem_filter.mpr ⟨xmem, by simp⟩
        rw [h (key x)] at hm
        exact (List.mem_filter.mp hm).1
      have ha := reuse a (a::l) (b::r) hf List.mem_cons_self
      have hb := reuse b (b::r) (a::l) (fun i => (hf i).symm) List.mem_cons_self
      have hba : key b ≤ key a := by
        rcases List.mem_cons.mp ha with e | e
        · rw [e]
        · exact hr.1 _ e
      have hab : key a ≤ key b := by
        rcases List.mem_cons.mp hb with e | e
        · rw [e]
        · exact hl.1 _ e
      have hk : key a = key b := le_antisymm hab hba
      have hhead := hf (key a)
      have heq : a = b := by simpa [hk] using congrArg List.head? hhead
      subst b
      congr 1
      apply ih _ hl.2 hr.2
      intro i
      have h := hf i
      simp only [List.filter_cons] at h
      split at h
      · exact (List.cons.inj h).2
      · exact h

 /-- Extraction followed by assembly recovers every slot-sorted label list. -/
theorem assemble_filters {V : Type*} (key : V → ℕ) (N : ℕ) (l : List V)
    (sorted : l.Pairwise (fun a b => key a ≤ key b))
    (bounded : ∀ x ∈ l, key x < N) :
    assemble N (fun i => l.filter (fun x => key x == i)) = l := by
  let B := fun i => l.filter (fun x => key x == i)
  have sound : ∀ ⦃i x⦄, i < N → x ∈ B i → key x = i := by
    intro i x _ hx
    have he := (List.mem_filter.mp hx).2
    simpa using he
  apply sorted_eq_of_filters key _ _ (assemble_sorted key N B sound) sorted
  intro i
  by_cases hi : i < N
  · exact recover_block key N B sound hi
  · trans []
    · apply List.filter_eq_nil_iff.mpr
      intro x hx he
      obtain ⟨j, hj, hxin⟩ := List.mem_flatMap.mp hx
      have he' : key x = i := by simpa using he
      have hs := sound (List.mem_range.mp hj) hxin
      have eji : j = i := hs.symm.trans he'
      exact hi (eji ▸ List.mem_range.mp hj)
    · symm
      apply List.filter_eq_nil_iff.mpr
      intro x hx he
      have eq : key x = i := by simpa using he
      exact hi (eq ▸ bounded x hx)


/-- Number of core labels already encountered before a list position. -/
def prefixCore {V : Type*} (H : Set V) [DecidablePred (· ∈ H)]
    (l : List V) (i : ℕ) : ℕ :=
  ((l.take i).filter (fun x => decide (x ∈ H))).length

private theorem prefixCore_step {V : Type*} (H : Set V) [DecidablePred (· ∈ H)]
    (l : List V) {i : ℕ} (hi : i < l.length) :
    prefixCore H l (i+1) = prefixCore H l i + if l[i] ∈ H then 1 else 0 := by
  unfold prefixCore
  rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.length_append]
  by_cases he : l[i] ∈ H <;> simp [he]

private theorem prefixCore_mono {V : Type*} (H : Set V) [DecidablePred (· ∈ H)]
    (l : List V) {i j : ℕ} (h : i ≤ j) :
    prefixCore H l i ≤ prefixCore H l j :=
  ((List.take_prefix_take_left (l := l) h).filter _).length_le

/-- Every repetition-free order reconstructs from the core ranks and ordered
outside gaps read from it. Each outsider's gap is the number of preceding
core labels; each core rank is this number plus one. -/
theorem reconstruct_prefix_slots {V : Type*} [DecidableEq V]
    (H : Set V) [DecidablePred (· ∈ H)] (l : List V) (nd : l.Nodup) :
    let g := fun x => prefixCore H l (l.idxOf x)
    let k := slot H (fun x => g x + 1) g
    assemble (2 * prefixCore H l l.length + 2)
      (fun i => l.filter (fun x => k x == i)) = l := by
  dsimp only
  apply assemble_filters
  · rw [List.pairwise_iff_get]
    intro i j hij
    have he₁ := nd.idxOf_getElem i
    have he₂ := nd.idxOf_getElem j
    simp only [List.get_eq_getElem, slot, he₁, he₂]
    have hstep := prefixCore_step H l i.isLt
    have hm := prefixCore_mono H l (show i.val + 1 ≤ j.val from hij)
    by_cases ha : l[i.val] ∈ H <;> by_cases hb : l[j.val] ∈ H <;>
      simp [ha, hb] at hstep ⊢ <;> omega
  · intro x hx
    have hi := List.idxOf_lt_length_iff.mpr hx
    have hstep := prefixCore_step H l hi
    rw [List.getElem_idxOf hi] at hstep
    have hm := prefixCore_mono H l (Nat.succ_le_of_lt hi)
    simp only [Nat.succ_eq_add_one] at hm
    by_cases ha : x ∈ H <;> simp [slot, ha] at hstep ⊢ <;> omega


/-- Prefix-derived ranks and gaps obey the core order and both gap endpoint
constraints whenever the original label order is a linear extension. -/
theorem extension_prefix_slots_allowed {V : Type*} [PartialOrder V] [DecidableEq V]
    (H : Set V) [DecidablePred (· ∈ H)] (l : List V)
    (all : ∀ x : V, x ∈ l) (ext : l.Pairwise (fun a b => ¬ b < a)) :
    let g := fun x => prefixCore H l (l.idxOf x)
    (∀ ⦃a b : V⦄, a ∈ H → b ∈ H → a < b → g a + 1 < g b + 1) ∧
    (∀ ⦃x c : V⦄, x ∉ H → c ∈ H → c < x → g c + 1 ≤ g x) ∧
    (∀ ⦃x c : V⦄, x ∉ H → c ∈ H → x < c → g x < g c + 1) := by
  dsimp only
  have idx : ∀ ⦃a b : V⦄, a < b → l.idxOf a < l.idxOf b := by
    intro a b hab
    let i : Fin l.length := ⟨l.idxOf a, List.idxOf_lt_length_iff.mpr (all a)⟩
    let j : Fin l.length := ⟨l.idxOf b, List.idxOf_lt_length_iff.mpr (all b)⟩
    have ei : l.get i = a := List.getElem_idxOf i.isLt
    have ej : l.get j = b := List.getElem_idxOf j.isLt
    by_contra! h
    have h : j ≤ i := h
    rcases lt_or_eq_of_le h with hlt | equ
    · exact (List.pairwise_iff_get.mp ext j i hlt) (by rw [ei,ej]; exact hab)
    · exact (ne_of_lt hab) (ei.symm.trans ((congrArg (fun q => l.get q) equ).symm.trans ej))
  have core_inc : ∀ ⦃a b : V⦄, a ∈ H → a < b →
      prefixCore H l (l.idxOf a) + 1 ≤ prefixCore H l (l.idxOf b) := by
    intro a b ha h
    have hi := List.idxOf_lt_length_iff.mpr (all a)
    have step := prefixCore_step H l hi
    rw [List.getElem_idxOf hi] at step
    simp only [ha, ite_true] at step
    exact step ▸ prefixCore_mono H l (show l.idxOf a + 1 ≤ l.idxOf b from idx h)
  refine ⟨?_, ?_, ?_⟩
  · intro a b ha _ hab
    have := core_inc ha hab
    omega
  · intro x c _ hc hcx
    exact core_inc hc hcx
  · intro x c _ _ hxc
    exact Nat.lt_succ_of_le (prefixCore_mono H l (le_of_lt (idx hxc)))

#print axioms extension_prefix_slots_allowed
#print axioms reconstruct_prefix_slots
/-- Ordered assignments to the slots of one type are exactly its permutations. -/
theorem label_orders_factorial {V : Type*} [DecidableEq V] (l : List V) (nd : l.Nodup) :
    l.permutations.toFinset.card = l.length.factorial := by
  rw [List.toFinset_card_of_nodup (List.nodup_permutations l nd), List.length_permutations]


/-- Independent orderings of distinct labels in each type have the
product-of-factorials cardinality.  Each factor is the fiber of a fixed type
word: one ordering of that type's labels, to be read left to right. -/
theorem label_orders_product {I V : Type*} [DecidableEq I] [Fintype I] [DecidableEq V]
    (labels : I → List V) (nd : ∀ i, (labels i).Nodup) :
    Fintype.card ((i : I) → ↥((labels i).permutations.toFinset)) =
      ∏ i, (labels i).length.factorial := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_coe, label_orders_factorial _ (nd _)]

#print axioms label_orders_product
#print axioms assemble_filters
#print axioms label_orders_factorial
#print axioms recover_block
#print axioms assemble_injective_on_blocks
#print axioms hasse_assemble_isLinearExtension
end HasseGapReconstruction
