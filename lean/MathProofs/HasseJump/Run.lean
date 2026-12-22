import MathProofs.HasseJump.Steps
import MathProofs.HasseJump.Treedepth

/-!
# The programme on a schedule of an elimination forest

A *schedule* of a forest given by parent pointers lists every vertex once with its chain of
ancestors, children before parents (`IsSched`). The programme's table at a vertex is then
correct for the arcs introduced in its subtree (`store_correct`), and the programme's value is
the greatest size of a selection realized for the whole relation of arcs (`run_eq_maxSel`) —
for the covers of a strict order, the greatest number of bumps of a linear extension
(`run_eq_maxBumps`).
-/

namespace HasseJump

open Finset
open HasseTreedepth

/-! ### Schedules of a forest -/

section Schedule

variable {V : Type*}

/-- The chain of ancestors of `x`, from the root to the parent of `x`. -/
inductive Chain (parent : V → Option V) : V → List V → Prop
  | root (x : V) : parent x = none → Chain parent x []
  | cons (y x : V) (a : List V) : parent x = some y → Chain parent y a → Chain parent x (a ++ [y])

variable {parent : V → Option V}

/-- A vertex has one chain of ancestors. -/
theorem chain_unique : ∀ {x : V} {a₁ a₂ : List V}, Chain parent x a₁ → Chain parent x a₂ → a₁ = a₂
  | _, _, _, .root x hx, .root _ _ => rfl
  | _, _, _, .root x hx, .cons y _ a hy _ => by
      rw [hx] at hy
      exact absurd hy (by simp)
  | _, _, _, .cons y x a hy _, .root _ hx => by
      rw [hx] at hy
      exact absurd hy (by simp)
  | _, _, _, .cons y x a hy h, .cons y' _ a' hy' h' => by
      have hyy : y = y' := Option.some.inj (hy.symm.trans hy')
      subst hyy
      have : a = a' := chain_unique h h'
      subst this
      rfl

/-- The part of a chain before one of its elements is that element's own chain. -/
theorem chain_prefix : ∀ {x : V} {a : List V}, Chain parent x a →
    ∀ z ∈ a, ∃ a₁ a₂, a = a₁ ++ z :: a₂ ∧ Chain parent z a₁
  | _, _, .root _ _, z, hz => absurd hz List.not_mem_nil
  | _, _, .cons y x a hy h, z, hz => by
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨a₁, a₂, heq, hc⟩ := chain_prefix h z hz
        refine ⟨a₁, a₂ ++ [y], ?_, hc⟩
        rw [heq, List.append_assoc]
        rfl
      · obtain ⟨rfl⟩ := List.mem_singleton.1 hz
        exact ⟨a, [], by simp, h⟩

/-- The last entry of the chain of a vertex that has a parent is that parent. -/
theorem chain_cons_inv {x : V} {a : List V} {w : V} (h : Chain parent x a) (hw : parent x = some w) :
    ∃ a', a = a' ++ [w] ∧ Chain parent w a' := by
  cases h with
  | root _ hx => rw [hw] at hx; exact absurd hx (by simp)
  | cons y x a' hy h' =>
      have : y = w := Option.some.inj (hy.symm.trans hw)
      subst this
      exact ⟨a', rfl, h'⟩

/-- An ancestor of a vertex with a chain is the vertex or in the chain. -/
theorem chain_of_anc : ∀ {x : V} {a : List V}, Chain parent x a → ∀ {z : V}, Anc parent x z →
    z = x ∨ z ∈ a := by
  intro x a h
  induction h with
  | root x hx =>
      intro z hz
      by_cases hxz : x = z
      · exact Or.inl hxz.symm
      · obtain ⟨w, hw, -⟩ := anc_split hz hxz
        rw [hx] at hw
        exact absurd hw (by simp)
  | cons y x a' hy h' ih =>
      intro z hz
      by_cases hxz : x = z
      · exact Or.inl hxz.symm
      · obtain ⟨w, hw, hanc⟩ := anc_split hz hxz
        have hwy : w = y := Option.some.inj (hw.symm.trans hy)
        subst hwy
        rcases ih hanc with rfl | hz'
        · exact Or.inr (List.mem_append_right _ List.mem_cons_self)
        · exact Or.inr (List.mem_append_left _ hz')

section Index

variable [DecidableEq V]

/-- A schedule of the forest `parent`: every vertex once, with its chain of ancestors, and
every vertex before each of its ancestors. -/
structure IsSched (parent : V → Option V) (S : Schedule V) : Prop where
  /-- No vertex is scheduled twice. -/
  nodup : (S.map Prod.fst).Nodup
  /-- Every entry carries the chain of ancestors of its vertex. -/
  chain : ∀ p ∈ S, Chain parent p.1 p.2
  /-- Every vertex is scheduled. -/
  total : ∀ x : V, x ∈ S.map Prod.fst
  /-- A vertex comes before each of its ancestors. -/
  order : ∀ p ∈ S, ∀ y ∈ p.2, (S.map Prod.fst).idxOf p.1 < (S.map Prod.fst).idxOf y

variable {S : Schedule V}

omit [DecidableEq V] in
/-- Every vertex has an entry. -/
theorem sched_entry_of_mem {x : V} (hx : x ∈ S.map Prod.fst) :
    ∃ a, (x, a) ∈ S := by
  obtain ⟨p, hp, hpx⟩ := List.mem_map.1 hx
  obtain ⟨x', a⟩ := p
  have : x' = x := hpx
  subst this
  exact ⟨a, hp⟩

/-- The entry of a vertex is its vertex with its chain. -/
theorem sched_of_chain (hS : IsSched parent S) {x : V} {a : List V} (hc : Chain parent x a) :
    (x, a) ∈ S := by
  obtain ⟨a', hmem⟩ := sched_entry_of_mem (hS.total x)
  have : a' = a := chain_unique (hS.chain _ hmem) hc
  subst this
  exact hmem

/-- A vertex has one entry. -/
theorem sched_unique (hS : IsSched parent S) {x : V} {a₁ a₂ : List V} (h₁ : (x, a₁) ∈ S)
    (h₂ : (x, a₂) ∈ S) : a₁ = a₂ :=
  congrArg Prod.snd (List.inj_on_of_nodup_map hS.nodup h₁ h₂ rfl)

/-- The part of the chain of `x` before an ancestor `z` of `x` is the chain of `z`. -/
theorem sched_split (hS : IsSched parent S) {x z : V} {a : List V} (hmem : (x, a) ∈ S)
    (hz : z ∈ a) : ∃ a₁ a₂, a = a₁ ++ z :: a₂ ∧ (z, a₁) ∈ S := by
  obtain ⟨a₁, a₂, heq, hc⟩ := chain_prefix (hS.chain _ hmem) z hz
  exact ⟨a₁, a₂, heq, sched_of_chain hS hc⟩

/-- The chain of a scheduled vertex has no repetition. -/
theorem chain_nodup_of_sched (hS : IsSched parent S) :
    ∀ {x : V} {a : List V}, Chain parent x a → a.Nodup := by
  intro x a h
  induction h with
  | root _ _ => exact List.nodup_nil
  | cons y x a hy hc ih =>
      have hmy : (y, a) ∈ S := sched_of_chain hS hc
      have hnot : y ∉ a := by
        intro hya
        obtain ⟨b₁, b₂, heq', hmemy'⟩ := sched_split hS hmy hya
        have hb : b₁ = a := sched_unique hS hmemy' hmy
        rw [hb] at heq'
        have hlen := congrArg List.length heq'
        simp only [List.length_append, List.length_cons] at hlen
        omega
      refine List.nodup_append.2 ⟨ih, List.nodup_singleton y, ?_⟩
      intro a' ha' b hb
      rw [List.mem_singleton.1 hb]
      intro h
      exact hnot (h ▸ ha')

/-- A vertex is not one of its ancestors. -/
theorem not_mem_chain_of_sched (hS : IsSched parent S) {x : V} {a : List V} (hmem : (x, a) ∈ S) :
    x ∉ a := by
  intro hx
  obtain ⟨b₁, b₂, heq, hmemx⟩ := sched_split hS hmem hx
  have hb : b₁ = a := sched_unique hS hmemx hmem
  rw [hb] at heq
  have hlen := congrArg List.length heq
  simp only [List.length_append, List.length_cons] at hlen
  omega

/-- The bag of a scheduled vertex has no repetition. -/
theorem bag_nodup_of_sched (hS : IsSched parent S) {x : V} {a : List V} (hmem : (x, a) ∈ S) :
    (a ++ [x]).Nodup := by
  refine List.nodup_append.2 ⟨chain_nodup_of_sched hS (hS.chain _ hmem), List.nodup_singleton x, ?_⟩
  intro a' ha' b hb
  rw [List.mem_singleton.1 hb]
  intro h
  exact not_mem_chain_of_sched hS hmem (h ▸ ha')

/-- The first element of the chain of a scheduled vertex is a root, scheduled with no
ancestor. -/
theorem chain_head_root (hS : IsSched parent S) {x r : V} {a : List V} (hmem : (x, r :: a) ∈ S) :
    parent r = none ∧ (r, []) ∈ S := by
  obtain ⟨a₁, a₂, heq, hmemr⟩ := sched_split hS hmem (List.mem_cons_self)
  have ha : a₁ = [] := by
    have hnd : (r :: a).Nodup := chain_nodup_of_sched hS (hS.chain _ hmem)
    have hr : r ∉ a := (List.nodup_cons.1 hnd).1
    cases a₁ with
    | nil => rfl
    | cons w t =>
        rw [List.cons_append] at heq
        obtain ⟨-, ha'⟩ := List.cons.inj heq
        rw [ha'] at hr
        exact absurd (List.mem_append_right _ List.mem_cons_self) hr
  subst ha
  refine ⟨?_, hmemr⟩
  have hc := hS.chain _ hmemr
  generalize hl : ([] : List V) = l at hc
  cases hc with
  | root _ hx => exact hx
  | cons y x a' hy _ =>
      simp at hl

/-- The position of the entry of a vertex. -/
theorem sched_idx_of_entry (hS : IsSched parent S) {x : V} {a : List V} (hmem : (x, a) ∈ S)
    (v0 : V) : (S.map Prod.fst).idxOf x < S.length ∧
      S.getD ((S.map Prod.fst).idxOf x) (v0, []) = (x, a) := by
  obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.1 hmem
  obtain ⟨hi, hSi⟩ := List.getElem?_eq_some_iff.1 hi'
  have hlen : (S.map Prod.fst).length = S.length := List.length_map _
  have hmap : (S.map Prod.fst)[i] = x := by
    rw [List.getElem_map, hSi]
  have hidx : (S.map Prod.fst).idxOf x = i := by
    have h := List.get_idxOf hS.nodup (l := S.map Prod.fst) (i := ⟨i, by rw [hlen]; exact hi⟩)
    rw [List.get_eq_getElem, hmap] at h
    exact h
  refine ⟨by rw [hidx]; exact hi, ?_⟩
  rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hSi]

end Index

end Schedule

/-! ### Prefixes -/

section Prefix

variable {α : Type*}

/-- A prefix of a list with one more element is a prefix of the list or the whole list. -/
theorem prefix_append_single {l₁ l : List α} {x : α} (h : l₁ <+: l ++ [x]) :
    l₁ <+: l ∨ l₁ = l ++ [x] := by
  rw [List.prefix_iff_eq_take] at h
  have h3 : l₁.length = min l₁.length (l ++ [x]).length := by
    have h3 := congrArg List.length h
    rw [List.length_take] at h3
    exact h3
  rcases le_or_gt l₁.length l.length with hle | hlt
  · refine Or.inl (List.prefix_iff_eq_take.2 ?_)
    calc l₁ = (l ++ [x]).take l₁.length := h
      _ = l.take l₁.length := by
          rw [List.take_append, Nat.sub_eq_zero_of_le hle, List.take_zero, List.append_nil]
  · have hlen : l₁.length = (l ++ [x]).length := by
      have h4 : (l ++ [x]).length ≤ l₁.length := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        exact Nat.succ_le_of_lt hlt
      rw [h3, Nat.min_eq_right h4]
    refine Or.inr ?_
    calc l₁ = (l ++ [x]).take l₁.length := h
      _ = l ++ [x] := List.take_of_length_le (le_of_eq hlen.symm)

end Prefix

/-! ### The bags and subtrees of a schedule -/

section Tree

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The vertex at the position `i` of the schedule. -/
def vtx (v0 : V) (S : Schedule V) (i : ℕ) : V := (S.getD i (v0, [])).1

/-- The chain of ancestors at the position `i` of the schedule. -/
def anc (v0 : V) (S : Schedule V) (i : ℕ) : List V := (S.getD i (v0, [])).2

/-- The bag at the position `i`: the chain of ancestors, then the vertex. -/
def bagp (v0 : V) (S : Schedule V) (i : ℕ) : List V := anc v0 S i ++ [vtx v0 S i]

/-- The closed subtree of the position `i`: the positions whose bag extends the bag of `i`. -/
def tree (v0 : V) (S : Schedule V) (i : ℕ) : List ℕ :=
  (List.range S.length).filter fun j => decide (bagp v0 S i <+: bagp v0 S j)

/-- The children of the position `i`: the earlier positions whose chain is the bag of `i`. -/
def kids (v0 : V) (S : Schedule V) (i : ℕ) : List ℕ :=
  (List.range i).filter fun j => decide (anc v0 S j = bagp v0 S i)

/-- The arcs introduced at `i`: between its vertex and each of its ancestors. -/
def arcsAt (v0 : V) (S : Schedule V) (cov : V → V → Bool) (i : ℕ) : V → V → Bool :=
  fun x y => cov x y && ((decide (x = vtx v0 S i) && decide (y ∈ anc v0 S i)) ||
    (decide (y = vtx v0 S i) && decide (x ∈ anc v0 S i)))

/-- The arcs introduced in the closed subtree of `i`. -/
def arcsTree (v0 : V) (S : Schedule V) (cov : V → V → Bool) (i : ℕ) : V → V → Bool :=
  bigOr ((tree v0 S i).map (arcsAt v0 S cov))

variable {parent : V → Option V} {S : Schedule V} {v0 : V}

omit [DecidableEq V] [Fintype V] in
theorem bagp_eq (v0 : V) (S : Schedule V) (i : ℕ) :
    bagp v0 S i = anc v0 S i ++ [vtx v0 S i] := rfl

omit [Fintype V] in
theorem mem_tree {i j : ℕ} : j ∈ tree v0 S i ↔ j < S.length ∧ bagp v0 S i <+: bagp v0 S j := by
  simp [tree, List.mem_filter, List.mem_range]

omit [Fintype V] in
theorem mem_kids {i j : ℕ} : j ∈ kids v0 S i ↔ j < i ∧ anc v0 S j = bagp v0 S i := by
  simp [kids, List.mem_filter, List.mem_range]

omit [Fintype V] in
theorem tree_nodup (v0 : V) (S : Schedule V) (i : ℕ) : (tree v0 S i).Nodup :=
  (List.nodup_range).filter _

omit [Fintype V] in
theorem kids_nodup (v0 : V) (S : Schedule V) (i : ℕ) : (kids v0 S i).Nodup :=
  (List.nodup_range).filter _

omit [DecidableEq V] [Fintype V] in
/-- The entry at a position of the schedule. -/
theorem sched_entry_at {i : ℕ} (hi : i < S.length) : (vtx v0 S i, anc v0 S i) ∈ S := by
  have h : S.getD i (v0, []) = S[i]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  unfold vtx anc
  rw [h]
  exact List.getElem_mem hi

omit [Fintype V] in
/-- The position of a vertex is the position of its entry. -/
theorem idx_eq (hS : IsSched parent S) {i : ℕ} (hi : i < S.length) :
    (S.map Prod.fst).idxOf (vtx v0 S i) = i := by
  have h : S.getD i (v0, []) = S[i]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hlen : (S.map Prod.fst).length = S.length := List.length_map _
  have hlen' : i < (S.map Prod.fst).length := by rw [hlen]; exact hi
  have h1 := List.getElem_map (f := Prod.fst) (l := S) (i := i) (h := hlen')
  have hmap : (S.map Prod.fst)[i] = vtx v0 S i := by
    unfold vtx
    rw [h1, h]
  have hidx := List.get_idxOf hS.nodup (l := S.map Prod.fst) (i := ⟨i, by rw [hlen]; exact hi⟩)
  rw [List.get_eq_getElem, hmap] at hidx
  exact hidx

omit [Fintype V] in
/-- Different positions carry different vertices. -/
theorem vtx_inj (hS : IsSched parent S) {i j : ℕ} (hi : i < S.length) (hj : j < S.length)
    (h : vtx v0 S i = vtx v0 S j) : i = j := by
  have h1 := idx_eq (v0 := v0) hS hi
  have h2 := idx_eq (v0 := v0) hS hj
  rw [h] at h1
  exact h1.symm.trans h2

omit [Fintype V] in
/-- The position of an entry. -/
theorem idx_of_entry (hS : IsSched parent S) {x : V} {a : List V} (hmem : (x, a) ∈ S) :
    ∃ i, i < S.length ∧ vtx v0 S i = x ∧ anc v0 S i = a := by
  obtain ⟨h1, h2⟩ := sched_idx_of_entry hS hmem v0
  refine ⟨_, h1, ?_, ?_⟩
  · unfold vtx
    rw [h2]
  · unfold anc
    rw [h2]

omit [Fintype V] in
/-- A vertex comes before its ancestors. -/
theorem idx_lt_of_mem_anc (hS : IsSched parent S) {x : V} {a : List V} (hmem : (x, a) ∈ S) {z : V}
    (hz : z ∈ a) : (S.map Prod.fst).idxOf x < (S.map Prod.fst).idxOf z := by
  simpa using hS.order (x, a) hmem z hz

omit [Fintype V] in
/-- A child of `i` is in the tree of `i`, and its bag extends the bag of `i`. -/
theorem kids_mem_tree {i c : ℕ} (hi : i < S.length) (hc : c ∈ kids v0 S i) :
    c ∈ tree v0 S i := by
  obtain ⟨h1, h2⟩ := mem_kids.1 hc
  rw [mem_tree, ← h2]
  exact ⟨Nat.lt_trans h1 hi, List.prefix_append (anc v0 S c) [vtx v0 S c]⟩

omit [Fintype V] in
theorem kids_pos {i : ℕ} (hi : i < S.length) {c : ℕ} (hc : c ∈ kids v0 S i) :
    c < S.length := Nat.lt_trans (mem_kids.1 hc).1 hi

omit [Fintype V] in
theorem kids_bag {i c : ℕ} (hc : c ∈ kids v0 S i) :
    bagp v0 S c = bagp v0 S i ++ [vtx v0 S c] := by
  rw [bagp_eq, (mem_kids.1 hc).2]

omit [DecidableEq V] [Fintype V] in
theorem bagp_len (v0 : V) (S : Schedule V) (i : ℕ) :
    (bagp v0 S i).length = (anc v0 S i).length + 1 := by
  rw [bagp_eq, List.length_append, List.length_cons, List.length_nil]

omit [Fintype V] in
theorem kids_len {i c : ℕ} (hc : c ∈ kids v0 S i) :
    (bagp v0 S c).length = (bagp v0 S i).length + 1 := by
  rw [kids_bag hc, List.length_append, List.length_cons, List.length_nil]

omit [Fintype V] in
/-- The tree of a child of `i` is in the tree of `i`. -/
theorem mem_tree_of_mem_tree_kid {i c j : ℕ} (hi : i < S.length) (hc : c ∈ kids v0 S i)
    (hj : j ∈ tree v0 S c) : j ∈ tree v0 S i := by
  rw [mem_tree] at hj ⊢
  obtain ⟨h1, h2⟩ := hj
  exact ⟨h1, List.IsPrefix.trans (mem_tree.1 (kids_mem_tree hi hc)).2 h2⟩

omit [Fintype V] in
/-- A position of the tree of `i` other than `i` comes before `i`. -/
theorem tree_pos_lt (hS : IsSched parent S) {i : ℕ} (hi : i < S.length) {j : ℕ}
    (hj : j ∈ tree v0 S i) (hij : j ≠ i) : j < i := by
  obtain ⟨hj', hpref⟩ := mem_tree.1 hj
  rw [bagp_eq, bagp_eq] at hpref
  have hne : vtx v0 S j ≠ vtx v0 S i := fun h => hij (vtx_inj hS hj' hi h)
  rcases prefix_append_single hpref with h | h
  · -- the bag of i is a prefix of the chain of j
    have hmem : vtx v0 S i ∈ anc v0 S j := by
      obtain ⟨t, ht⟩ := h
      rw [← ht]
      exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    have horder := hS.order (vtx v0 S j, anc v0 S j) (sched_entry_at hj') _ hmem
    rw [idx_eq (v0 := v0) hS hi, idx_eq (v0 := v0) hS hj'] at horder
    exact horder
  · -- the bags of i and j coincide: impossible
    obtain ⟨-, hlast⟩ := List.append_inj' h (by simp)
    exact absurd (vtx_inj hS hj' hi (List.singleton_inj.1 hlast).symm) hij

omit [Fintype V] in
/-- A position of the tree of `i` other than `i` is a child of `i` or in the tree of a child. -/
theorem mem_tree_iff (hS : IsSched parent S) {i : ℕ} (hi : i < S.length) {j : ℕ}
    (hj : j ∈ tree v0 S i) (hij : j ≠ i) : ∃ c ∈ kids v0 S i, j ∈ tree v0 S c := by
  obtain ⟨hj', hpref⟩ := mem_tree.1 hj
  rw [bagp_eq, bagp_eq] at hpref
  rcases prefix_append_single hpref with h | h
  · -- the bag of i is a prefix of the chain of j
    obtain ⟨l, hl⟩ := h
    rcases l with _ | ⟨w, l'⟩
    · exact ⟨j, (mem_kids (v0 := v0)).2 ⟨tree_pos_lt hS hi hj hij, by rw [← hl, List.append_nil, bagp_eq]⟩,
        (mem_tree (v0 := v0)).2 ⟨hj', List.prefix_refl _⟩⟩
    · have hw : w ∈ anc v0 S j := by
        rw [← hl]
        exact List.mem_append_right _ List.mem_cons_self
      obtain ⟨a₁, a₂, heq, hmemw⟩ := sched_split hS (sched_entry_at hj') hw
      -- the chain of j has no repetition, so w is not in the bag of i
      have hnd : ((anc v0 S i ++ [vtx v0 S i]) ++ w :: l').Nodup := by
        rw [hl]
        exact chain_nodup_of_sched hS (hS.chain _ (sched_entry_at hj'))
      have hwb : w ∉ anc v0 S i ++ [vtx v0 S i] := by
        intro hmemw'
        have h := (List.nodup_append.1 hnd).2.2
        exact h w hmemw' w List.mem_cons_self rfl
      -- the position of w in the chain of j is the length of the bag of i and of the chain of w
      have hidx1 : (anc v0 S j).idxOf w = a₁.length := by
        rw [heq, idxOf_append_right (not_mem_chain_of_sched hS hmemw), List.idxOf_cons_self,
          Nat.zero_add]
      have hidx2 : (anc v0 S j).idxOf w = (anc v0 S i ++ [vtx v0 S i]).length := by
        rw [← hl, idxOf_append_right hwb, List.idxOf_cons_self, Nat.zero_add]
      have hlen : a₁.length = (anc v0 S i ++ [vtx v0 S i]).length :=
        hidx1.symm.trans hidx2
      have hp1 : a₁ <+: anc v0 S j := ⟨w :: a₂, heq.symm⟩
      have ha : a₁ = anc v0 S i ++ [vtx v0 S i] := by
        rcases List.prefix_or_prefix_of_prefix hp1 ⟨_, hl⟩ with hp | hp
        · exact List.IsPrefix.eq_of_length hp hlen
        · exact (List.IsPrefix.eq_of_length hp hlen.symm).symm
      obtain ⟨c, hc, hcv, hca⟩ := idx_of_entry hS hmemw
      have hanc : anc v0 S c = bagp v0 S i := by
        rw [hca, ha, bagp_eq]
      -- the child comes before `i`, of which it is a descendant
      have hci : c < i := by
        have horder := hS.order (vtx v0 S c, anc v0 S c) (sched_entry_at hc) (vtx v0 S i) (by
          rw [hanc, bagp_eq]
          exact List.mem_append_right _ List.mem_cons_self)
        rw [idx_eq (v0 := v0) hS hi, idx_eq (v0 := v0) hS hc] at horder
        exact horder
      have hbagc : bagp v0 S c = (anc v0 S i ++ [vtx v0 S i]) ++ [w] := by
        rw [bagp_eq, hca, ha, hcv]
      have hancj : anc v0 S j = ((anc v0 S i ++ [vtx v0 S i]) ++ [w]) ++ l' := by
        rw [← hl]
        simp only [List.append_assoc, List.singleton_append]
        rfl
      exact ⟨c, (mem_kids (v0 := v0)).2 ⟨hci, hanc⟩, (mem_tree (v0 := v0)).2 ⟨hj', by
        rw [hbagc, bagp_eq, hancj]
        exact List.IsPrefix.trans (List.prefix_append _ _) (List.prefix_append _ _)⟩⟩
  · -- the bags of i and j coincide: impossible
    obtain ⟨-, hlast⟩ := List.append_inj' h (by simp)
    exact absurd (vtx_inj hS hj' hi (List.singleton_inj.1 hlast).symm) hij

omit [Fintype V] in
/-- The vertices of the tree of a child of `i` are not in the bag of `i`. -/
theorem not_mem_bag_of_tree_kid (hS : IsSched parent S) {i : ℕ} (hi : i < S.length) {c : ℕ}
    (hc : c ∈ kids v0 S i) {j : ℕ} (hj : j ∈ tree v0 S c) : vtx v0 S j ∉ bagp v0 S i := by
  intro hmem
  rw [bagp_eq, List.mem_append, List.mem_singleton] at hmem
  have hplen := List.IsPrefix.length_le (mem_tree.1 hj).2
  rw [kids_len hc, bagp_len, bagp_len] at hplen
  rcases hmem with hmem | hmem
  · obtain ⟨a₁, a₂, heq, hmemj⟩ := sched_split hS (sched_entry_at hi) hmem
    have ha : a₁ = anc v0 S j := sched_unique hS hmemj (sched_entry_at (mem_tree.1 hj).1)
    have hlen := congrArg List.length heq
    simp only [List.length_append, List.length_cons] at hlen
    rw [ha] at hlen
    omega
  · have hji : j = i := vtx_inj hS (mem_tree.1 hj).1 hi hmem
    rw [hji] at hplen
    omega

omit [Fintype V] in
/-- The elements of the chains of the tree of `i` are in the bag of `i` or are vertices of the
tree. -/
theorem mem_bag_or_tree (hS : IsSched parent S) {i : ℕ} {j : ℕ}
    (hj : j ∈ tree v0 S i) {z : V} (hz : z ∈ anc v0 S j) :
    z ∈ bagp v0 S i ∨ ∃ k ∈ tree v0 S i, vtx v0 S k = z := by
  obtain ⟨hj', hpref⟩ := mem_tree.1 hj
  obtain ⟨a₁, a₂, heq, hmemz⟩ := sched_split hS (sched_entry_at hj') hz
  obtain ⟨k, hk, hkv, hka⟩ := idx_of_entry (v0 := v0) hS hmemz
  have hpbagj : bagp v0 S j = a₁ ++ (z :: a₂ ++ [vtx v0 S j]) := by
    rw [bagp_eq, heq, List.append_assoc]
  have hp1 : a₁ <+: bagp v0 S j := ⟨_, hpbagj.symm⟩
  have hkbag : bagp v0 S k = a₁ ++ [z] := by
    rw [bagp_eq, hka, hkv]
  have hktree : bagp v0 S i <+: a₁ → k ∈ tree v0 S i := fun hp => by
    refine (mem_tree (v0 := v0)).2 ⟨hk, ?_⟩
    rw [hkbag]
    exact List.IsPrefix.trans hp (List.prefix_append _ _)
  rcases List.prefix_or_prefix_of_prefix hp1 hpref with hp | hp
  · -- the chain of z extends the bag of i
    obtain ⟨t, ht⟩ := hp
    -- what follows the chain of z in the bag of j
    obtain ⟨s, hs⟩ := hpref
    have hs' : (a₁ ++ t) ++ s = bagp v0 S j := by
      rw [ht]
      exact hs
    have htp : t <+: z :: a₂ ++ [vtx v0 S j] :=
      ⟨s, (List.append_right_inj a₁).1
        (((List.append_assoc a₁ t s).symm.trans hs').trans hpbagj)⟩
    rcases t with _ | ⟨z', t''⟩
    · -- the bag of i is the chain of z
      refine Or.inr ⟨k, hktree ?_, hkv⟩
      rw [← ht, List.append_nil]
    · rcases List.prefix_cons_iff.1 htp with heq' | ⟨t₀, hcons, htp₀⟩
      · exact absurd heq' (by simp)
      · -- z is the element after the bag of i
        have hz' : z' = z := (List.cons.inj hcons).1
        refine Or.inl ?_
        rw [← ht, hz']
        exact List.mem_append_right _ List.mem_cons_self
  · -- the bag of i is a prefix of the chain of z
    exact Or.inr ⟨k, hktree hp, hkv⟩

omit [Fintype V] in
/-- The trees of two children of `i` are disjoint. -/
theorem tree_kids_disjoint (hS : IsSched parent S) {i : ℕ} (hi : i < S.length) {c c' : ℕ}
    (hc : c ∈ kids v0 S i) (hc' : c' ∈ kids v0 S i) (hne : c ≠ c') {k : ℕ}
    (hk : k ∈ tree v0 S c) (hk' : k ∈ tree v0 S c') : False := by
  have h1 := (mem_tree.1 hk).2
  have h2 := (mem_tree.1 hk').2
  have hlen : (bagp v0 S c).length = (bagp v0 S c').length := by
    simp only [kids_bag hc, kids_bag hc', List.length_append, List.length_cons, List.length_nil]
  have hbag : bagp v0 S c = bagp v0 S c' := by
    rcases List.prefix_or_prefix_of_prefix h1 h2 with hp | hp
    · exact List.IsPrefix.eq_of_length hp hlen
    · exact (List.IsPrefix.eq_of_length hp hlen.symm).symm
  rw [kids_bag hc, kids_bag hc'] at hbag
  obtain ⟨-, hlast⟩ := List.append_inj' hbag (by simp)
  exact hne (vtx_inj hS (kids_pos hi hc) (kids_pos hi hc') (List.singleton_inj.1 hlast))

omit [Fintype V] in
/-- The two ends of an arc introduced at a position. -/
theorem arcsAt_mem {i : ℕ} {x y : V} (hxy : arcsAt v0 S cov i x y = true) :
    (x = vtx v0 S i ∧ y ∈ anc v0 S i) ∨ (y = vtx v0 S i ∧ x ∈ anc v0 S i) := by
  simp only [arcsAt, Bool.and_eq_true, Bool.or_eq_true_iff, Bool.and_eq_true] at hxy
  simp only [decide_eq_true_eq] at hxy
  exact hxy.2

omit [Fintype V] in
/-- An arc introduced in the tree of a child of `i` has one end at a vertex of the tree, outside
the bag of `i`, and its other end in the bag of `i` or at a vertex of the tree. -/
theorem arcsTree_kids_endpoints (hS : IsSched parent S) {i : ℕ} (hi : i < S.length) {c : ℕ}
    (hc : c ∈ kids v0 S i) {x y : V} (hxy : arcsTree v0 S cov c x y = true) :
    ∃ j ∈ tree v0 S c, (x = vtx v0 S j ∧
        (y ∈ bagp v0 S i ∨ ∃ k ∈ tree v0 S c, vtx v0 S k = y)) ∨
      (y = vtx v0 S j ∧ (x ∈ bagp v0 S i ∨ ∃ k ∈ tree v0 S c, vtx v0 S k = x)) := by
  obtain ⟨E, hE, hExy⟩ := (bigOr_true _ x y).1 hxy
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hE
  have hjxy : arcsAt v0 S cov j x y = true := hExy
  have hbag : ∀ z ∈ anc v0 S j, z ∈ bagp v0 S i ∨ ∃ k ∈ tree v0 S c, vtx v0 S k = z := by
    intro z hz
    rcases mem_bag_or_tree hS hj hz with h | ⟨k, hk, hkv⟩
    · rw [kids_bag hc, List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨c, (mem_tree (v0 := v0)).2 ⟨kids_pos hi hc, List.prefix_refl _⟩, h.symm⟩
    · exact Or.inr ⟨k, hk, hkv⟩
  rcases arcsAt_mem hjxy with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · exact ⟨j, hj, Or.inl ⟨hx, hbag y hy⟩⟩
  · exact ⟨j, hj, Or.inr ⟨hy, hbag x hx⟩⟩

/-- The arcs introduced in the trees of two children of `i` are apart with respect to the bag of
`i`. -/
theorem apart_arcsTree_kids (hS : IsSched parent S) {i : ℕ} (hi : i < S.length) {c c' : ℕ}
    (hc : c ∈ kids v0 S i) (hc' : c' ∈ kids v0 S i) (hne : c ≠ c') (cov : V → V → Bool) :
    Apart (bagp v0 S i) (arcsTree v0 S cov c) (arcsTree v0 S cov c') := by
  -- an element in the bag or the tree of `c` and in the bag or the tree of `c'` is in the bag
  have hin : ∀ z : V, (z ∈ bagp v0 S i ∨ ∃ k ∈ tree v0 S c, vtx v0 S k = z) →
      (z ∈ bagp v0 S i ∨ ∃ k' ∈ tree v0 S c', vtx v0 S k' = z) → z ∈ bagp v0 S i := by
    intro z h1 h2
    rcases h1 with h | ⟨k, hk, hkv⟩
    · exact h
    · rcases h2 with h | ⟨k', hk', hkv'⟩
      · exact h
      · have hkk' : k = k' :=
          vtx_inj hS (mem_tree.1 hk).1 (mem_tree.1 hk').1 (hkv.trans hkv'.symm)
        exact absurd (hkk' ▸ hk') (fun h =>
          tree_kids_disjoint hS hi hc hc' hne hk h)
  -- both ends of an arc of the tree of a child
  have hends : ∀ {d : ℕ}, d ∈ kids v0 S i → ∀ {x y : V}, arcsTree v0 S cov d x y = true →
      (x ∈ bagp v0 S i ∨ ∃ k ∈ tree v0 S d, vtx v0 S k = x) ∧
      (y ∈ bagp v0 S i ∨ ∃ k ∈ tree v0 S d, vtx v0 S k = y) := by
    intro d hd x y hxy
    obtain ⟨j, hj, hend⟩ := arcsTree_kids_endpoints hS hi hd hxy
    rcases hend with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact ⟨by rw [hx]; exact Or.inr ⟨j, hj, rfl⟩, hy⟩
    · exact ⟨hx, by rw [hy]; exact Or.inr ⟨j, hj, rfl⟩⟩
  refine ⟨?_, ?_⟩
  · intro x y hxy
    refine Bool.eq_false_iff.2 ?_
    intro hxy'
    obtain ⟨hx, hy⟩ := hends hc hxy
    obtain ⟨hx', hy'⟩ := hends hc' hxy'
    have hxb : x ∈ bagp v0 S i := hin x hx hx'
    have hyb : y ∈ bagp v0 S i := hin y hy hy'
    obtain ⟨j, hj, hend⟩ := arcsTree_kids_endpoints hS hi hc hxy
    rcases hend with ⟨hx0, -⟩ | ⟨hy0, -⟩
    · rw [hx0] at hxb
      exact absurd hxb (not_mem_bag_of_tree_kid hS hi hc hj)
    · rw [hy0] at hyb
      exact absurd hyb (not_mem_bag_of_tree_kid hS hi hc hj)
  · intro z hz hz'
    have hmem : ∀ {d : ℕ}, d ∈ kids v0 S i → ∀ {E : V → V → Bool},
        E = arcsTree v0 S cov d → z ∈ endsOf E → z ∈ bagp v0 S i ∨ ∃ k ∈ tree v0 S d, vtx v0 S k = z := by
      intro d hd E hE hzend
      rw [hE, mem_endsOf] at hzend
      rcases hzend with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact (hends hd hy).1
      · exact (hends hd hy).2
    rcases hmem hc rfl hz with h | ⟨k, hk, hkv⟩
    · exact h
    · rcases hmem hc' rfl hz' with h | ⟨k', hk', hkv'⟩
      · exact h
      · have hkk' : k = k' :=
          vtx_inj hS (mem_tree.1 hk).1 (mem_tree.1 hk').1 (hkv.trans hkv'.symm)
        exact absurd (hkk' ▸ hk') (fun h =>
          tree_kids_disjoint hS hi hc hc' hne hk h)

omit [DecidableEq V] [Fintype V] in
/-- Two relations of arcs that hold of the same pairs are equal. -/
theorem rel_eq_of_true_iff {E E' : V → V → Bool} (h : ∀ x y, E x y = true ↔ E' x y = true) :
    E = E' := by
  funext x y
  cases hx : E x y with
  | true =>
      have h' := (h x y).1 hx
      rw [h']
  | false =>
      have h' : E' x y = false := Bool.eq_false_iff.2 fun ht => by
        have h2 := (h x y).2 ht
        rw [h2] at hx
        exact Bool.noConfusion hx
      rw [h']

omit [Fintype V] in
/-- The arcs introduced in the tree of `i` are those introduced at `i` and those introduced in
the trees of its children. -/
theorem arcsTree_eq (hS : IsSched parent S) {i : ℕ} (hi : i < S.length) (cov : V → V → Bool) :
    arcsTree v0 S cov i = unionR (arcsAt v0 S cov i)
      (bigOr (((kids v0 S i).flatMap (tree v0 S)).map (arcsAt v0 S cov))) := by
  refine rel_eq_of_true_iff fun x y => ?_
  show bigOr ((tree v0 S i).map (arcsAt v0 S cov)) x y = true ↔ _
  rw [bigOr_true, unionR_true, bigOr_true]
  constructor
  · rintro ⟨E, hE, hExy⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hE
    rcases eq_or_ne j i with rfl | hij
    · exact Or.inl hExy
    · obtain ⟨c, hc, hjc⟩ := mem_tree_iff hS hi hj hij
      refine Or.inr ⟨arcsAt v0 S cov j, ?_, hExy⟩
      exact List.mem_map.2 ⟨j, List.mem_flatMap.2 ⟨c, hc, hjc⟩, rfl⟩
  · rintro (hxy | ⟨E', hE', hExy⟩)
    · refine ⟨arcsAt v0 S cov i, ?_, hxy⟩
      exact List.mem_map.2 ⟨i, (mem_tree (v0 := v0)).2 ⟨hi, List.prefix_refl _⟩, rfl⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hE'
      obtain ⟨c, hc, hlc⟩ := List.mem_flatMap.1 hl
      refine ⟨arcsAt v0 S cov l, ?_, hExy⟩
      exact List.mem_map.2 ⟨l, mem_tree_of_mem_tree_kid hi hc hlc, rfl⟩

end Tree


/-! ### Introducing the arcs between a vertex and its ancestors -/

section Fold

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The arcs between `v` and the first `m` vertices of `a`. -/
def arcsTo (cov : V → V → Bool) (a : List V) (v : V) (m : ℕ) : V → V → Bool :=
  fun x y => cov x y && (decide (x = v ∧ y ∈ a.take m) || decide (y = v ∧ x ∈ a.take m))

omit [Fintype V] in
theorem arcsTo_true {cov : V → V → Bool} {a : List V} {v : V} {m : ℕ} {x y : V} :
    arcsTo cov a v m x y = true ↔
      cov x y = true ∧ ((x = v ∧ y ∈ a.take m) ∨ (y = v ∧ x ∈ a.take m)) := by
  simp only [arcsTo, Bool.and_eq_true, Bool.or_eq_true_iff, decide_eq_true_eq]

omit [DecidableEq V] [Fintype V] in
/-- Two Booleans that hold of the same conditions are equal. -/
theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

omit [Fintype V] in
theorem arcsTo_zero (cov : V → V → Bool) (a : List V) (v : V) : arcsTo cov a v 0 = noArcs := by
  funext x y
  simp [arcsTo, noArcs]

omit [Fintype V] in
theorem arcsTo_full (cov : V → V → Bool) (a : List V) (v : V) :
    arcsTo cov a v a.length =
      fun x y => cov x y && (decide (x = v ∧ y ∈ a) || decide (y = v ∧ x ∈ a)) := by
  funext x y
  rw [arcsTo]
  exact congrArg _ (by rw [List.take_length])

omit [Fintype V] in
/-- The `m`-th step adds the arcs between `v` and `a[m]`. -/
theorem arcsTo_succ (cov : V → V → Bool) (a : List V) (v : V) {m : ℕ} (hm : m < a.length)
    (x y : V) :
    arcsTo cov a v (m + 1) x y = (arcsTo cov a v m x y ||
      (cov x y && decide (x = v ∧ y = a[m])) || (cov x y && decide (y = v ∧ x = a[m]))) := by
  have ht : a.take (m + 1) = a.take m ++ [a[m]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hm]
    rfl
  simp only [arcsTo, ht, List.mem_append, List.mem_singleton]
  by_cases hc : cov x y = true
  · rw [hc]
    refine bool_eq_of_iff ?_
    simp only [Bool.or_eq_true_iff, Bool.and_eq_true, decide_eq_true_eq]
    tauto
  · rw [Bool.eq_false_iff.2 hc]
    simp only [Bool.false_and, Bool.or_false]

omit [Fintype V] in
/-- The element at position `m` is not among the first `m` elements. -/
theorem not_mem_take_self {a : List V} {m : ℕ} (ha : a.Nodup) (hm : m < a.length) :
    a[m] ∉ a.take m := by
  rw [List.mem_take_iff_idxOf_lt (List.getElem_mem hm)]
  have h := List.get_idxOf ha ⟨m, hm⟩
  rw [List.get_eq_getElem] at h
  rw [h]
  exact Nat.lt_irrefl m

omit [Fintype V] in
/-- The arcs of the first `m` steps do not contain the arc from `v` to `a[m]`, nor the other
one. -/
theorem arcsTo_new (cov : V → V → Bool) (a : List V) (v : V) {m : ℕ} (ha : a.Nodup)
    (hm : m < a.length) (hv : v ∉ a) (x y : V)
    (hxy : (x = v ∧ y = a[m]) ∨ (y = v ∧ x = a[m])) :
    arcsTo cov a v m x y = false := by
  have h1 : decide (v = v ∧ a[m] ∈ a.take m) = false :=
    decide_eq_false (fun h => not_mem_take_self ha hm h.2)
  have h2 : decide (a[m] = v ∧ v ∈ a.take m) = false :=
    decide_eq_false (fun h => hv (h.1 ▸ List.getElem_mem hm))
  rw [arcsTo]
  rcases hxy with hxy | hxy
  · rw [hxy.1, hxy.2, h1, h2]
    simp
  · rw [hxy.1, hxy.2, h1, h2]
    simp

omit [Fintype V] in
/-- Selecting the arc from `v` to `a[m]`. -/
theorem arcsTo_succ_fst (cov : V → V → Bool) (a : List V) (v : V) {m : ℕ} (ha : a.Nodup)
    (hm : m < a.length) (hv : v ∉ a) (h1 : cov v a[m] = true) (h2 : cov a[m] v = false) :
    arcsTo cov a v (m + 1) = addArc (arcsTo cov a v m) v a[m] := by
  funext x y
  rw [arcsTo_succ cov a v hm x y]
  unfold addArc
  have ham : a[m] ≠ v := fun h => hv (h ▸ List.getElem_mem hm)
  by_cases hxy : x = v ∧ y = a[m]
  · rw [hxy.1, hxy.2, arcsTo_new cov a v ha hm hv v a[m] (Or.inl ⟨rfl, rfl⟩), h1,
      decide_eq_true (⟨rfl, rfl⟩ : v = v ∧ a[m] = a[m]),
      decide_eq_false (fun h : a[m] = v ∧ v = a[m] => ham h.1)]
    rfl
  · rw [decide_eq_false hxy]
    by_cases hyx : y = v ∧ x = a[m]
    · rw [hyx.1, hyx.2, h2]
      simp
    · rw [decide_eq_false hyx]
      simp only [Bool.and_false, Bool.or_false]

omit [Fintype V] in
/-- Selecting the arc from `a[m]` to `v`. -/
theorem arcsTo_succ_snd (cov : V → V → Bool) (a : List V) (v : V) {m : ℕ} (ha : a.Nodup)
    (hm : m < a.length) (hv : v ∉ a) (h1 : cov v a[m] = false) (h2 : cov a[m] v = true) :
    arcsTo cov a v (m + 1) = addArc (arcsTo cov a v m) a[m] v := by
  funext x y
  rw [arcsTo_succ cov a v hm x y]
  unfold addArc
  have ham : a[m] ≠ v := fun h => hv (h ▸ List.getElem_mem hm)
  by_cases hxy : y = v ∧ x = a[m]
  · rw [hxy.1, hxy.2, arcsTo_new cov a v ha hm hv a[m] v (Or.inr ⟨rfl, rfl⟩), h2,
      decide_eq_true (⟨rfl, rfl⟩ : v = v ∧ a[m] = a[m]),
      decide_eq_false (fun h : a[m] = v ∧ v = a[m] => ham h.1),
      decide_eq_true (⟨rfl, rfl⟩ : a[m] = a[m] ∧ v = v)]
    rfl
  · rw [decide_eq_false hxy, decide_eq_false (fun h : x = a[m] ∧ y = v => hxy ⟨h.2, h.1⟩)]
    by_cases hyx : x = v ∧ y = a[m]
    · rw [hyx.1, hyx.2, h1]
      simp
    · rw [decide_eq_false hyx]
      simp only [Bool.and_false, Bool.or_false]

omit [Fintype V] in
/-- Neither arc is selected. -/
theorem arcsTo_succ_none (cov : V → V → Bool) (a : List V) (v : V) {m : ℕ} (ha : a.Nodup)
    (hm : m < a.length) (hv : v ∉ a) (h1 : cov v a[m] = false) (h2 : cov a[m] v = false) :
    arcsTo cov a v (m + 1) = arcsTo cov a v m := by
  funext x y
  rw [arcsTo_succ cov a v hm x y]
  by_cases hxy : (x = v ∧ y = a[m]) ∨ (y = v ∧ x = a[m])
  · obtain hxy | hxy := hxy
    · rw [hxy.1, hxy.2, arcsTo_new cov a v ha hm hv v a[m] (Or.inl ⟨rfl, rfl⟩), h1]
      simp only [Bool.false_and, Bool.or_false]
    · rw [hxy.1, hxy.2, arcsTo_new cov a v ha hm hv a[m] v (Or.inr ⟨rfl, rfl⟩), h2]
      simp only [Bool.false_and, Bool.or_false]
  · rw [decide_eq_false (fun h => hxy (Or.inl h)), decide_eq_false (fun h => hxy (Or.inr h))]
    simp only [Bool.and_false, Bool.or_false]

variable (wt : V × V → ℕ)

omit [DecidableEq V] [Fintype V] in
/-- The fold of `arcsFold` on the bag `a ++ [v]`. -/
theorem arcsFold_eq (U : ℕ → List State) (cov : V → V → Bool) (a : List V) (v : V) (T : Table) :
    weightedArcsFold wt (U (a.length + 1)) cov (a ++ [v]) v T = (List.range a.length).foldl
      (fun T k => bif cov v (a.getD k v) then weightedArcStep (wt (v, a.getD k v)) (U (a.length + 1)) a.length k T
        else bif cov (a.getD k v) v then weightedArcStep (wt (a.getD k v, v)) (U (a.length + 1)) k a.length T else T) T := by
  unfold weightedArcsFold
  have hl : (a ++ [v]).length - 1 = a.length := by simp
  rw [hl]
  refine List.foldl_ext _ _ _ ?_
  intro T k hk
  have hk' : k < a.length := by simpa using hk
  have hlen : (a ++ [v]).length = a.length + 1 := by simp
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (l := a ++ [v]) (by rw [hlen]; exact Nat.lt_succ_of_lt hk'),
    List.getElem?_eq_getElem (l := a) hk', Option.getD_some, Option.getD_some,
    List.getElem_append_left hk']

/-- **The fold that introduces the arcs between `v` and the vertices of `a` keeps the table
correct.** The relation `E` of the arcs introduced before has no arc between `v` and `a`, and
`cov` is asymmetric. -/
theorem arcsFold_correct (U : ℕ → List State) (cov : V → V → Bool) {a : List V} {v : V}
    (ha : a.Nodup) (hv : v ∉ a) (hasym : ∀ x y, cov x y = true → cov y x = false)
    (E : V → V → Bool) (hE : ∀ z ∈ a, E v z = false ∧ E z v = false) {T : Table}
    (hT : Correct wt E (a ++ [v]) T) (hU : ∀ s, s ∈ U (a.length + 1) ↔ s ∈ allStates (a.length + 1)) :
    Correct wt (unionR E (arcsTo cov a v a.length)) (a ++ [v])
      (weightedArcsFold wt (U (a.length + 1)) cov (a ++ [v]) v T) := by
  have hb : (a ++ [v]).Nodup := List.nodup_append.2 ⟨ha, List.nodup_singleton v,
    fun x hx y hy h => hv (show v ∈ a by rw [← List.mem_singleton.1 hy, ← h]; exact hx)⟩
  have hget : ∀ k (hk : k < a.length), (a ++ [v])[k]'(by simp; omega) = a[k]'hk := fun k hk =>
    List.getElem_append_left hk
  have hlast : (a ++ [v])[a.length] = v := List.getElem_concat_length rfl (by simp)
  have hU' : ∀ s, s ∈ U (a ++ [v]).length ↔ s ∈ allStates (a ++ [v]).length := by
    simpa using hU
  have hl2 : (a ++ [v]).length = a.length + 1 := by simp
  have key : ∀ m, m ≤ a.length → Correct wt (unionR E (arcsTo cov a v m)) (a ++ [v])
      ((List.range m).foldl
        (fun T k => bif cov v (a.getD k v) then weightedArcStep (wt (v, a.getD k v)) (U (a.length + 1)) a.length k T
          else bif cov (a.getD k v) v then weightedArcStep (wt (a.getD k v, v)) (U (a.length + 1)) k a.length T else T) T) := by
    intro m
    induction m with
    | zero =>
        have he : unionR E (arcsTo cov a v 0) = E := by
          rw [arcsTo_zero]
          funext x y
          simp [unionR, noArcs]
        simpa [he] using hT
    | succ m ih =>
        intro hm
        have hm' : m < a.length := Nat.lt_of_succ_le hm
        have h1 := ih (Nat.le_of_lt hm')
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm', Option.getD_some]
        cases h1m : cov v a[m] with
        | true =>
            -- the arc from v to a[m]
            have h2m : cov a[m] v = false := hasym v a[m] h1m
            simp only [Bool.cond_true]
            have hnew : unionR E (arcsTo cov a v m) v a[m] = false := by
              rw [unionR, (hE a[m] (List.getElem_mem hm')).1, Bool.false_or]
              exact arcsTo_new cov a v ha hm' hv v a[m] (Or.inl ⟨rfl, rfl⟩)
            have hfold := arcStep_correct wt (a ++ [v]) hb (unionR E (arcsTo cov a v m)) v a[m]
              a.length m (by simp) (by simp; omega) hlast (hget m hm') hnew hU' h1
            have heq : addArc (unionR E (arcsTo cov a v m)) v a[m] =
                unionR E (arcsTo cov a v (m + 1)) := by
              funext x y
              simp only [arcsTo_succ_fst cov a v ha hm' hv h1m h2m, unionR, addArc, Bool.or_assoc]
            rw [heq] at hfold
            rw [hl2] at hfold
            exact hfold
        | false =>
            simp only [Bool.cond_false]
            cases h2m : cov a[m] v with
            | true =>
                -- the arc from a[m] to v
                simp only [Bool.cond_true]
                have hnew : unionR E (arcsTo cov a v m) a[m] v = false := by
                  rw [unionR, (hE a[m] (List.getElem_mem hm')).2, Bool.false_or]
                  exact arcsTo_new cov a v ha hm' hv a[m] v (Or.inr ⟨rfl, rfl⟩)
                have hfold := arcStep_correct wt (a ++ [v]) hb (unionR E (arcsTo cov a v m)) a[m] v
                  m a.length (by simp; omega) (by simp) (hget m hm') hlast hnew hU' h1
                have heq : addArc (unionR E (arcsTo cov a v m)) a[m] v =
                    unionR E (arcsTo cov a v (m + 1)) := by
                  funext x y
                  simp only [arcsTo_succ_snd cov a v ha hm' hv h1m h2m, unionR, addArc, Bool.or_assoc]
                rw [heq] at hfold
                rw [hl2] at hfold
                exact hfold
            | false =>
                -- nothing
                simp only [Bool.cond_false]
                have heq : unionR E (arcsTo cov a v m) = unionR E (arcsTo cov a v (m + 1)) := by
                  rw [arcsTo_succ_none cov a v ha hm' hv h1m h2m]
                rw [heq] at h1
                exact h1
  have hf := key a.length le_rfl
  rw [arcsFold_eq]
  exact hf

end Fold


/-! ### The tables of the schedule -/

section Store

variable {V : Type*} [DecidableEq V] [Fintype V]
variable (wt : V × V → ℕ)

variable {parent : V → Option V} {S : Schedule V} {v0 : V}

omit [Fintype V] in
/-- Equal lists of vertices, compared position by position. -/
theorem eqV_iff (v0 : V) (l l' : List V) : eqV v0 l l' = true ↔ l = l' := by
  induction l generalizing l' with
  | nil => cases l' <;> simp [eqV]
  | cons x l ih =>
    cases l' with
    | nil => simp [eqV]
    | cons y l' =>
      have h1 : decide ((x :: l).length = (y :: l').length) = decide (l.length = l'.length) := by
        simp only [List.length_cons, decide_eq_decide]
        exact Nat.add_left_inj
      have h2 : ((List.range (x :: l).length).all fun k =>
            decide ((x :: l).getD k v0 = (y :: l').getD k v0)) =
          (decide (x = y) && (List.range l.length).all fun k => decide (l.getD k v0 = l'.getD k v0)) := by
        rw [List.length_cons, all_range_succ]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
      unfold eqV
      rw [h1, h2, Bool.and_left_comm]
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨rfl, hlen, hall⟩
        exact congrArg _ (ext_getD v0 hlen fun k hk => hall k (List.mem_range.2 hk))
      · intro h
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact ⟨rfl, rfl, fun k _ => rfl⟩

omit [Fintype V] in
/-- A position is a child of another when its chain of ancestors is the bag of the other. -/
theorem isChild_iff {j i : ℕ} : isChild v0 S j i = true ↔ anc v0 S j = bagp v0 S i := by
  simp only [isChild, Bool.and_eq_true, decide_eq_true_eq, eqV_iff, anc, bagp, vtx]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    refine ⟨?_, h⟩
    have hn := congrArg List.length h
    simp only [List.length_append, List.length_singleton] at hn
    omega

omit [Fintype V] in
theorem isChild_eq (v0 : V) (S : Schedule V) (i : ℕ) :
    (List.range i).filter (fun j => isChild v0 S j i) = kids v0 S i := by
  unfold kids
  refine List.filter_congr fun j _ => ?_
  cases h : isChild v0 S j i with
  | true => rw [isChild_iff.1 h]; simp
  | false =>
      exact (decide_eq_false (fun h' => absurd (isChild_iff.2 h') (by rw [h]; simp))).symm

omit [DecidableEq V] [Fintype V] in
/-- Reading a prefix at a position of the prefix. -/
theorem getD_take {α : Type*} (d : α) {l : List α} {i j : ℕ} (hj : j < i) :
    (l.take i).getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]

omit [DecidableEq V] [Fintype V] in
/-- Reading an extended list at a position of the list. -/
theorem getD_append_left {α : Type*} (d : α) {l l' : List α} {j : ℕ}
    (hj : j < l.length) : (l ++ l').getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  have h1 : j < (l ++ l').length := by simp; omega
  rw [List.getElem?_eq_getElem h1, List.getElem_append_left hj]
  have h2 : j < l.length := hj
  rw [List.getElem?_eq_getElem h2]

omit [DecidableEq V] [Fintype V] in
/-- The entry at a position of a list written as a list with one more entry. -/
theorem getD_append_right {α : Type*} (S : List α) (p : α) (d : α) :
    (S ++ [p]).getD S.length d = p := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
    List.getElem_append_right (by simp), List.getElem_singleton (by simp), Option.getD_some]

omit [Fintype V] in
/-- One more entry in the schedule gives one more table, computed from the tables before. -/
theorem store_append_one (U : ℕ → List State) (cov : V → V → Bool) (v0 : V) (S : Schedule V)
    (p : V × List V) :
    weightedStore wt U cov v0 (S ++ [p]) = weightedStore wt U cov v0 S ++ [weightedNodeTab wt U cov p.2 p.1
      (((List.range S.length).filter fun j => isChild v0 (S ++ [p]) j S.length).map fun j =>
        (weightedStore wt U cov v0 S).getD j [])] := by
  unfold weightedStore
  have hl : (S ++ [p]).length = S.length + 1 := by simp
  rw [hl, List.range_succ, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  -- the steps before the last one read the entries of S only
  have hsteps : ∀ (st : List Table) (i : ℕ), i < S.length →
      st ++ [weightedNodeTab wt U cov ((S ++ [p]).getD i (v0, [])).2 ((S ++ [p]).getD i (v0, [])).1
        (((List.range i).filter fun j => isChild v0 (S ++ [p]) j i).map fun j => st.getD j [])] =
      st ++ [weightedNodeTab wt U cov (S.getD i (v0, [])).2 (S.getD i (v0, [])).1
        (((List.range i).filter fun j => isChild v0 S j i).map fun j => st.getD j [])] := by
    intro st i hi
    have hchild : ∀ j (hj : j < i), isChild v0 (S ++ [p]) j i = isChild v0 S j i := by
      intro j hj
      unfold isChild
      rw [getD_append_left _ (by omega), getD_append_left _ hi]
    rw [getD_append_left _ hi]
    refine congrArg _ ?_
    rw [← List.filter_congr (fun j hj => hchild j (List.mem_range.1 hj))]
  rw [List.foldl_ext _ _ _ (fun st i hi => hsteps st i (List.mem_range.1 hi)), getD_append_right]

omit [Fintype V] in
/-- A schedule has one table per entry. -/
theorem store_length (U : ℕ → List State) (cov : V → V → Bool) (v0 : V) (S : Schedule V) :
    (weightedStore wt U cov v0 S).length = S.length := by
  induction S using List.reverseRecOn with
  | nil => rfl
  | append_singleton S p ih =>
      rw [store_append_one, List.length_append, List.length_singleton, ih]
      simp

omit [Fintype V] in
/-- The tables of a schedule start with the tables of a prefix of it. -/
theorem store_take_append (U : ℕ → List State) (cov : V → V → Bool) (v0 : V) :
    ∀ (S₂ S₁ : Schedule V), (weightedStore wt U cov v0 (S₁ ++ S₂)).take S₁.length = weightedStore wt U cov v0 S₁ := by
  intro S₂
  induction S₂ with
  | nil =>
      intro S₁
      rw [List.append_nil]
      exact List.take_of_length_le (by rw [store_length])
  | cons p S₂ ih =>
      intro S₁
      have h1 : S₁ ++ p :: S₂ = (S₁ ++ [p]) ++ S₂ := by simp
      have h2 := ih (S₁ ++ [p])
      have hlen : List.length (S₁ ++ [p]) = List.length S₁ + 1 := by simp
      rw [hlen] at h2
      calc (weightedStore wt U cov v0 (S₁ ++ p :: S₂)).take S₁.length
          = (weightedStore wt U cov v0 ((S₁ ++ [p]) ++ S₂)).take S₁.length := by rw [← h1]
        _ = ((weightedStore wt U cov v0 ((S₁ ++ [p]) ++ S₂)).take (List.length S₁ + 1)).take S₁.length := by
            rw [List.take_take]
            simp
        _ = (weightedStore wt U cov v0 (S₁ ++ [p])).take S₁.length := by rw [h2]
        _ = weightedStore wt U cov v0 S₁ := by
            rw [store_append_one, List.take_append, store_length,
              List.take_of_length_le (by rw [store_length]), Nat.sub_self, List.take_zero,
              List.append_nil]

omit [Fintype V] in
/-- The last table of a schedule ending with `p` is the table of `p`. -/
theorem store_last (U : ℕ → List State) (cov : V → V → Bool) (v0 : V) (S : Schedule V)
    (p : V × List V) :
    (weightedStore wt U cov v0 (S ++ [p])).getD S.length [] = weightedNodeTab wt U cov p.2 p.1
      (((List.range S.length).filter fun j => isChild v0 (S ++ [p]) j S.length).map fun j =>
        (weightedStore wt U cov v0 S).getD j []) := by
  rw [store_append_one, ← store_length, getD_append_right]

omit [Fintype V] in
/-- The table at a position is computed from the tables of the positions before it. -/
theorem store_nth (U : ℕ → List State) (cov : V → V → Bool) (v0 : V) (S : Schedule V) (i : ℕ)
    (hi : i < S.length) :
    (weightedStore wt U cov v0 S).getD i [] = weightedNodeTab wt U cov (anc v0 S i) (vtx v0 S i)
      ((kids v0 S i).map fun j => (weightedStore wt U cov v0 S).getD j []) := by
  have hsplit : S = (S.take i ++ [S[i]'hi]) ++ S.drop (i + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hi]
    exact (List.take_append_drop i S).symm
  have htake : (weightedStore wt U cov v0 S).take (i + 1) = weightedStore wt U cov v0 (S.take i ++ [S[i]'hi]) := by
    have h1 := store_take_append wt U cov v0 (S.drop (i + 1)) (S.take i ++ [S[i]'hi])
    have hlen : (S.take i ++ [S[i]'hi]).length = i + 1 := by simp; omega
    rw [hlen] at h1
    conv_lhs => rw [hsplit]
    exact h1
  -- the table at i is the last table of the schedule cut after i
  have hgetD : (weightedStore wt U cov v0 S).getD i [] =
      (weightedStore wt U cov v0 (S.take i ++ [S[i]'hi])).getD i [] := by
    calc (weightedStore wt U cov v0 S).getD i [] = ((weightedStore wt U cov v0 S).take (i + 1)).getD i [] :=
          (getD_take ([] : Table) (Nat.lt_succ_self i)).symm
      _ = _ := by rw [htake]
  have hlen' : (S.take i).length = i := by rw [List.length_take]; omega
  have hlast := store_last wt U cov v0 (S.take i) (S[i]'hi)
  rw [hlen'] at hlast
  -- the entries of the cut schedule agree with those of the schedule before i, and at i
  have hentry : ∀ j (hj : j < i),
      (S.take i ++ [S[i]'hi]).getD j (v0, []) = S.getD j (v0, []) := fun j hj =>
    (getD_append_left _ (by rw [hlen']; exact hj)).trans (getD_take _ hj)
  have hself : (S.take i ++ [S[i]'hi]).getD i (v0, []) = S.getD i (v0, []) := by
    have h1 := getD_append_right (S.take i) (S[i]'hi) (v0, [])
    rw [hlen'] at h1
    rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hchild : ∀ j (hj : j < i),
      isChild v0 (S.take i ++ [S[i]'hi]) j i = isChild v0 S j i := by
    intro j hj
    unfold isChild
    rw [hentry j hj, hself]
  have hk : (List.range i).filter (fun j => isChild v0 (S.take i ++ [S[i]'hi]) j i) = kids v0 S i := by
    rw [← isChild_eq]
    refine List.filter_congr fun j hj => ?_
    exact hchild j (List.mem_range.1 hj)
  rw [hk] at hlast
  -- the tables of the cut schedule before i are the tables of the schedule
  have htab : ∀ j (hj : j < i),
      (weightedStore wt U cov v0 (S.take i)).getD j [] = (weightedStore wt U cov v0 S).getD j [] := by
    intro j hj
    have h1 := store_take_append wt U cov v0 (S.drop i) (S.take i)
    rw [hlen', List.take_append_drop] at h1
    calc (weightedStore wt U cov v0 (S.take i)).getD j [] = ((weightedStore wt U cov v0 S).take i).getD j [] := by rw [h1]
      _ = (weightedStore wt U cov v0 S).getD j [] := getD_take ([] : Table) hj
  have hsi : (S[i]'hi : V × List V) = (vtx v0 S i, anc v0 S i) := by
    unfold vtx anc
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [hgetD, hlast, hsi]
  have hmap : (kids v0 S i).map (fun j => (weightedStore wt U cov v0 (S.take i)).getD j []) =
      (kids v0 S i).map (fun j => (weightedStore wt U cov v0 S).getD j []) :=
    List.map_congr_left fun j hj => htab j ((List.mem_range.1 (List.mem_filter.1 hj).1))
  exact congrArg _ hmap

end Store


/-! ### The table at every position is correct -/

section Correct

variable {V : Type*} [DecidableEq V] [Fintype V]
variable (wt : V × V → ℕ)

variable {parent : V → Option V} {S : Schedule V} {v0 : V}

/-- A union of relations apart from `E'` is apart from `E'`. -/
theorem apart_foldl_unionR (B : List V) :
    ∀ (l : List (V → V → Bool)) (E₀ E' : V → V → Bool), Apart B E₀ E' →
      (∀ E ∈ l, Apart B E E') → Apart B (l.foldl (fun T E => unionR T E) E₀) E'
  | [], _, _, h0, _ => h0
  | E :: l, E₀, E', h0, h => by
      rw [List.foldl_cons]
      exact apart_foldl_unionR B l (unionR E₀ E) E'
        (apart_union_left B E₀ E E' h0 (h E List.mem_cons_self))
        fun E'' hE'' => h E'' (List.mem_cons_of_mem _ hE'')

omit [DecidableEq V] [Fintype V] in
/-- The union of a list of relations holds of a pair when one of them does. -/
theorem foldl_unionR_true (E₀ : V → V → Bool) (l : List (V → V → Bool)) (x y : V) :
    (l.foldl (fun T E => unionR T E) E₀) x y = true ↔
      E₀ x y = true ∨ ∃ E ∈ l, E x y = true := by
  induction l generalizing E₀ with
  | nil => simp
  | cons E l ih =>
      rw [List.foldl_cons, ih (unionR E₀ E), unionR_true]
      constructor
      · rintro ((h | h) | ⟨E', hE', hx⟩)
        · exact Or.inl h
        · exact Or.inr ⟨E, List.mem_cons_self, h⟩
        · exact Or.inr ⟨E', List.mem_cons_of_mem _ hE', hx⟩
      · rintro (h | ⟨E', hE', hx⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.1 hE' with heq | hE'
          · exact Or.inl (Or.inr (by rw [← heq]; exact hx))
          · exact Or.inr ⟨E', hE', hx⟩

/-- **A fold of joins of tables correct for pairwise apart relations is correct for their
union.** Each table is correct for its relation on the bag extended by its own vertex; the
vertices are distinct, and the relations are pairwise apart. -/
theorem joinFold_correct (B : List V) (hb : B.Nodup) {U : List State}
    (hU : ∀ s, s ∈ U ↔ s ∈ allStates B.length) :
    ∀ (l : List (V × (V → V → Bool) × Table)) (E₀ : V → V → Bool) {T₀ : Table},
      (l.map Prod.fst).Nodup →
      Correct wt E₀ B T₀ → (∀ p ∈ l, Apart B E₀ p.2.1) →
      (∀ p ∈ l, (B ++ [p.1]).Nodup ∧ Correct wt p.2.1 (B ++ [p.1]) p.2.2) →
      (∀ p ∈ l, ∀ q ∈ l, p.1 ≠ q.1 → Apart B p.2.1 q.2.1) →
      Correct wt (l.foldl (fun T p => unionR T p.2.1) E₀) B
        (l.foldl (fun T p => join U T (forgetTab p.2.2)) T₀)
  | [], _, _, _, hT₀, _, _, _ => hT₀
  | p :: l, E₀, T₀, hnd, hT₀, hE, hC, hA => by
      obtain ⟨hndp, hcorrp⟩ := hC p List.mem_cons_self
      have h1 : Correct wt (unionR E₀ p.2.1) B (join U T₀ (forgetTab p.2.2)) :=
        join_correct wt B hb E₀ p.2.1 (hE p List.mem_cons_self) hU hT₀
          (forgetTab_correct wt B p.1 p.2.1 hcorrp hndp)
      have h2 := joinFold_correct B hb hU l (unionR E₀ p.2.1) (List.nodup_cons.1 hnd).2 h1
        (fun q hq => apart_union_left B E₀ p.2.1 q.2.1 (hE q (List.mem_cons_of_mem _ hq))
          (hA p List.mem_cons_self q (List.mem_cons_of_mem _ hq)
            (fun h => (List.nodup_cons.1 hnd).1 (by rw [h]; exact List.mem_map_of_mem hq))))
        (fun q hq => hC q (List.mem_cons_of_mem _ hq))
        (fun q hq q' hq' h => hA q (List.mem_cons_of_mem _ hq) q' (List.mem_cons_of_mem _ hq') h)
      exact h2


omit [Fintype V] in
/-- The full step of `arcsTo` on the chain of ancestors of a position is `arcsAt`. -/
theorem arcsTo_eq_arcsAt (cov : V → V → Bool) (i : ℕ) :
    arcsTo cov (anc v0 S i) (vtx v0 S i) (anc v0 S i).length = arcsAt v0 S cov i := by
  funext x y
  rw [arcsTo_full]
  simp [arcsAt]

omit [Fintype V] in
/-- The arcs of the tree of `i` are the arcs at `i` and the arcs of the trees of its children,
pair by pair. -/
theorem arcsTree_true (hS : IsSched parent S) {i : ℕ} (hi : i < S.length) (cov : V → V → Bool)
    (x y : V) :
    arcsTree v0 S cov i x y = true ↔
      (arcsAt v0 S cov i x y = true ∨ ∃ c ∈ kids v0 S i, arcsTree v0 S cov c x y = true) := by
  rw [arcsTree_eq hS hi cov, unionR_true, bigOr_true]
  constructor
  · rintro (h | ⟨E, hE, hxy⟩)
    · exact Or.inl h
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hE
      obtain ⟨c, hc, hl⟩ := List.mem_flatMap.1 hl
      exact Or.inr ⟨c, hc, (bigOr_true _ x y).2 ⟨_, List.mem_map.2 ⟨l, hl, rfl⟩, hxy⟩⟩
  · rintro (h | ⟨c, hc, hxy⟩)
    · exact Or.inl h
    · obtain ⟨E, hE, hxy⟩ := (bigOr_true _ x y).1 hxy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hE
      exact Or.inr ⟨arcsAt v0 S cov j,
        List.mem_map.2 ⟨j, List.mem_flatMap.2 ⟨c, hc, hj⟩, rfl⟩, hxy⟩

/-- **The table at every position of the schedule is correct for the arcs introduced in its
tree.** -/
theorem store_correct (U : ℕ → List State) (hU : ∀ b s, s ∈ U b ↔ s ∈ allStates b)
    (cov : V → V → Bool) (hasym : ∀ x y, cov x y = true → cov y x = false)
    (hS : IsSched parent S) :
    ∀ i, i < S.length → Correct wt (arcsTree v0 S cov i) (bagp v0 S i)
      ((weightedStore wt U cov v0 S).getD i []) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hentry : (vtx v0 S i, anc v0 S i) ∈ S := sched_entry_at hi
    have hbag : (anc v0 S i ++ [vtx v0 S i]).Nodup := bag_nodup_of_sched hS hentry
    have hxa : vtx v0 S i ∉ anc v0 S i := not_mem_chain_of_sched hS hentry
    have hbp : bagp v0 S i = anc v0 S i ++ [vtx v0 S i] := bagp_eq _ _ _
    rw [hbp]
    -- the children's tables
    have hC : ∀ c ∈ kids v0 S i,
        ((anc v0 S i ++ [vtx v0 S i] ++ [vtx v0 S c]).Nodup ∧
          Correct wt (arcsTree v0 S cov c) (anc v0 S i ++ [vtx v0 S i] ++ [vtx v0 S c])
            ((weightedStore wt U cov v0 S).getD c [])) := by
      intro c hc
      have hc' : c < S.length := kids_pos hi hc
      have hb : anc v0 S i ++ [vtx v0 S i] ++ [vtx v0 S c] = bagp v0 S c := by
        rw [kids_bag hc, bagp_eq]
      refine ⟨by rw [hb]; exact bag_nodup_of_sched hS (sched_entry_at hc'), ?_⟩
      rw [hb]
      exact ih c (mem_kids.1 hc).1 hc'
    have hA : ∀ c ∈ kids v0 S i, ∀ c' ∈ kids v0 S i, vtx v0 S c ≠ vtx v0 S c' →
        Apart (anc v0 S i ++ [vtx v0 S i]) (arcsTree v0 S cov c) (arcsTree v0 S cov c') := by
      intro c hc c' hc' hne
      exact apart_arcsTree_kids hS hi hc hc' (fun h => hne (by rw [h])) cov
    -- the list of the children
    have hnd : (((kids v0 S i).map fun c => (vtx v0 S c, arcsTree v0 S cov c,
        (weightedStore wt U cov v0 S).getD c [])).map Prod.fst).Nodup := by
      simp only [List.map_map]
      exact (kids_nodup v0 S i).map_on (f := fun c => vtx v0 S c)
        fun c hc c' hc' h => vtx_inj hS (kids_pos hi hc) (kids_pos hi hc') h
    have hmem : ∀ p ∈ (kids v0 S i).map (fun c => (vtx v0 S c, arcsTree v0 S cov c,
        (weightedStore wt U cov v0 S).getD c [])), ∃ c ∈ kids v0 S i, (vtx v0 S c, arcsTree v0 S cov c,
          (weightedStore wt U cov v0 S).getD c []) = p := fun p hp => List.mem_map.1 hp
    -- the fold of joins over the children's tables
    have hfold := joinFold_correct wt (anc v0 S i ++ [vtx v0 S i]) hbag
      (U := U ((anc v0 S i).length + 1)) (by simpa using hU ((anc v0 S i).length + 1))
      ((kids v0 S i).map fun c => (vtx v0 S c, arcsTree v0 S cov c, (weightedStore wt U cov v0 S).getD c []))
      noArcs hnd (init_correct wt _ hbag (hU _)) (fun p _ => apart_noArcs _ _)
      (fun p hp => by
        obtain ⟨c, hc, rfl⟩ := hmem p hp
        exact hC c hc)
      (fun p hp q hq hne => by
        obtain ⟨c, hc, rfl⟩ := hmem p hp
        obtain ⟨c', hc', rfl⟩ := hmem q hq
        exact hA c hc c' hc' hne)
    -- the relation of the arcs of the children, and the vertex of i has no such arc
    have hlen : (anc v0 S i ++ [vtx v0 S i]).length = (anc v0 S i).length + 1 := by simp
    rw [hlen] at hfold
    set l : List (V × (V → V → Bool) × Table) :=
      (kids v0 S i).map fun c => (vtx v0 S c, arcsTree v0 S cov c, (weightedStore wt U cov v0 S).getD c []) with hl
    set E : V → V → Bool := l.foldl (fun T p => unionR T p.2.1) noArcs with hEdef
    have htrue : ∀ p q : V, E p q = true ↔ ∃ c ∈ kids v0 S i, arcsTree v0 S cov c p q = true := by
      intro p q
      have h1 : E p q = true ↔ noArcs p q = true ∨ ∃ E' ∈ l.map fun p => p.2.1, E' p q = true := by
        rw [hEdef, ← List.foldl_map]
        exact foldl_unionR_true _ _ p q
      rw [h1]
      constructor
      · rintro (h | ⟨E', hE', hpq⟩)
        · exact absurd h (by unfold noArcs; simp)
        · rw [hl] at hE'
          simp only [List.map_map] at hE'
          obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hE'
          exact ⟨c, hc, hpq⟩
      · rintro ⟨c, hc, hpq⟩
        refine Or.inr ⟨_, ?_, hpq⟩
        rw [hl]
        simp only [List.map_map]
        exact List.mem_map.2 ⟨c, hc, rfl⟩
    have hnot : ∀ c ∈ kids v0 S i, ∀ j ∈ tree v0 S c, vtx v0 S j ∉ anc v0 S i ++ [vtx v0 S i] :=
      fun c hc j hj => not_mem_bag_of_tree_kid hS hi hc hj
    have hnew : ∀ z ∈ anc v0 S i, E (vtx v0 S i) z = false ∧ E z (vtx v0 S i) = false := by
      have hgen : ∀ p q : V, E p q = true → p ∈ anc v0 S i ++ [vtx v0 S i] →
          q ∈ anc v0 S i ++ [vtx v0 S i] → False := by
        intro p q hp hpB hqB
        obtain ⟨c, hc, hArcs⟩ := (htrue p q).1 hp
        have hArcs' : bigOr ((tree v0 S c).map (arcsAt v0 S cov)) p q = true := hArcs
        obtain ⟨E', hE', hjpq⟩ := (bigOr_true _ p q).1 hArcs'
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hE'
        rcases arcsAt_mem hjpq with ⟨hpj, hq⟩ | ⟨hqj, hp⟩
        · rw [hpj] at hpB
          exact hnot c hc j hj hpB
        · rw [hqj] at hqB
          exact hnot c hc j hj hqB
      intro z hz
      refine ⟨Bool.eq_false_iff.2 fun h => hgen _ _ h (by simp) (by simp [hz]),
        Bool.eq_false_iff.2 fun h => hgen _ _ h (by simp [hz]) (by simp)⟩
    -- the fold that introduces the arcs between the vertex of i and its ancestors
    have hchain : (anc v0 S i).Nodup := chain_nodup_of_sched hS (hS.chain _ hentry)
    have htab : l.foldl (fun T p => join (U ((anc v0 S i).length + 1)) T (forgetTab p.2.2))
        (init (U ((anc v0 S i).length + 1))) =
        ((kids v0 S i).map fun j => (weightedStore wt U cov v0 S).getD j []).foldl
          (fun T Tc => join (U ((anc v0 S i).length + 1)) T (forgetTab Tc))
          (init (U ((anc v0 S i).length + 1))) := by
      rw [hl]
      simp only [List.foldl_map]
    rw [htab] at hfold
    have hfold' := arcsFold_correct wt U cov hchain hxa hasym E hnew hfold
      (by simpa using hU ((anc v0 S i).length + 1))
    rw [arcsTo_eq_arcsAt] at hfold'
    -- the relation is the relation of the tree of i
    have hrel : unionR E (arcsAt v0 S cov i) = arcsTree v0 S cov i := by
      refine rel_eq_of_true_iff fun p q => ?_
      rw [unionR_true, htrue, arcsTree_true hS hi cov]
      constructor
      · rintro (⟨c, hc, h⟩ | h)
        · exact Or.inr ⟨c, hc, h⟩
        · exact Or.inl h
      · rintro (h | ⟨c, hc, h⟩)
        · exact Or.inr h
        · exact Or.inl ⟨c, hc, h⟩
    rw [hrel] at hfold'
    -- the table is the table of the position
    rw [store_nth wt U cov v0 S i hi]
    exact hfold'

end Correct


/-! ### The roots of the schedule -/

section Roots

variable {V : Type*} [DecidableEq V] [Fintype V]
variable (wt : V × V → ℕ)

variable {parent : V → Option V} {S : Schedule V} {v0 : V}

/-- The roots of the schedule: the positions without ancestors. -/
def roots (v0 : V) (S : Schedule V) : List ℕ :=
  (List.range S.length).filter fun i => (S.getD i (v0, [])).2.length == 0

omit [DecidableEq V] [Fintype V] in
theorem mem_roots {i : ℕ} : i ∈ roots v0 S ↔ i < S.length ∧ anc v0 S i = [] := by
  simp only [roots, List.mem_filter, List.mem_range, anc, beq_iff_eq, List.length_eq_zero_iff]

omit [DecidableEq V] [Fintype V] in
theorem roots_pos {i : ℕ} (hi : i ∈ roots v0 S) : i < S.length := (mem_roots.1 hi).1

omit [Fintype V] in
/-- The programme is the sum over the roots of the maxima of their tables. -/
theorem run_eq (U : ℕ → List State) (cov : V → V → Bool) (v0 : V) (S : Schedule V) :
    weightedRun wt U cov v0 S =
      ((roots v0 S).map fun i => maxList (((weightedStore wt U cov v0 S).getD i []).map Prod.snd)).sum := rfl

omit [DecidableEq V] [Fintype V] in
/-- The bag of a root is the root alone. -/
theorem bagp_root {i : ℕ} (hroot : anc v0 S i = []) : bagp v0 S i = [vtx v0 S i] := by
  rw [bagp_eq, hroot, List.nil_append]

omit [Fintype V] in
/-- A vertex scheduled without ancestors is at a root. -/
theorem root_of_entry (hS : IsSched parent S) {r : V} (hr : (r, []) ∈ S) :
    ∃ i, i ∈ roots v0 S ∧ vtx v0 S i = r ∧ anc v0 S i = [] := by
  obtain ⟨i, hi, hv, ha⟩ := idx_of_entry hS hr
  exact ⟨i, (mem_roots (v0 := v0)).2 ⟨hi, ha⟩, hv, ha⟩

omit [Fintype V] in
/-- A root is in its own tree, and its bag is a prefix of the bag of every position of its
tree. -/
theorem self_mem_tree {i : ℕ} (hi : i < S.length) (hroot : anc v0 S i = []) :
    i ∈ tree v0 S i := (mem_tree (v0 := v0)).2 ⟨hi, by rw [bagp_root hroot]⟩

omit [Fintype V] in
/-- **Every position is in the tree of a root.** -/
theorem mem_tree_roots (hS : IsSched parent S) {j : ℕ} (hj : j < S.length) :
    ∃ i ∈ roots v0 S, j ∈ tree v0 S i := by
  have hmem : (vtx v0 S j, anc v0 S j) ∈ S := sched_entry_at hj
  rcases han : anc v0 S j with _ | ⟨r, a⟩
  · exact ⟨j, (mem_roots (v0 := v0)).2 ⟨hj, han⟩, self_mem_tree hj han⟩
  · rw [han] at hmem
    obtain ⟨i, hi, hv, har⟩ := root_of_entry hS (chain_head_root hS hmem).2
    refine ⟨i, hi, (mem_tree (v0 := v0)).2 ⟨hj, ?_⟩⟩
    show bagp v0 S i <+: bagp v0 S j
    rw [bagp_root har, bagp_eq, han, ← hv]
    exact ⟨a ++ [vtx v0 S j], rfl⟩

omit [Fintype V] in
/-- **The trees of two roots are disjoint.** -/
theorem tree_roots_disjoint (hS : IsSched parent S) {i i' k : ℕ} (hi : i ∈ roots v0 S)
    (hi' : i' ∈ roots v0 S) (hk : k ∈ tree v0 S i) (hk' : k ∈ tree v0 S i') : i = i' := by
  have h1 := (mem_tree (v0 := v0)).1 hk
  have h2 := (mem_tree (v0 := v0)).1 hk'
  rw [bagp_root (mem_roots.1 hi).2] at h1
  rw [bagp_root (mem_roots.1 hi').2] at h2
  have h3 : [vtx v0 S i] = [vtx v0 S i'] := by
    rcases List.prefix_or_prefix_of_prefix h1.2 h2.2 with hp | hp
    · exact List.IsPrefix.eq_of_length hp rfl
    · exact (List.IsPrefix.eq_of_length hp rfl).symm
  have h4 : vtx v0 S i = vtx v0 S i' := List.singleton_inj.1 h3
  exact vtx_inj hS (roots_pos hi) (roots_pos hi') h4

omit [Fintype V] in
/-- The ends of an arc of the tree of a root are vertices of the tree, and the arc is an arc
of the relation. -/
theorem arcsTree_ends (hS : IsSched parent S) {i : ℕ} (hi : i ∈ roots v0 S) (cov : V → V → Bool)
    {x y : V} (hxy : arcsTree v0 S cov i x y = true) :
    (∃ k ∈ tree v0 S i, vtx v0 S k = x) ∧ (∃ k ∈ tree v0 S i, vtx v0 S k = y) ∧ cov x y = true := by
  obtain ⟨E, hE, hjxy⟩ := (bigOr_true _ x y).1 hxy
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hE
  have hcov : cov x y = true := by
    simp only [arcsAt, Bool.and_eq_true] at hjxy
    exact hjxy.1
  have hend : ∀ z ∈ anc v0 S j, ∃ k ∈ tree v0 S i, vtx v0 S k = z := by
    intro z hz
    rcases mem_bag_or_tree hS hj hz with h | ⟨k, hk, hkv⟩
    · rw [bagp_root (mem_roots.1 hi).2, List.mem_singleton] at h
      exact ⟨i, self_mem_tree (roots_pos hi) (mem_roots.1 hi).2, h.symm⟩
    · exact ⟨k, hk, hkv⟩
  obtain ⟨hx, hy⟩ | ⟨hy, hx⟩ := arcsAt_mem hjxy
  · exact ⟨⟨j, hj, hx.symm⟩, hend y hy, hcov⟩
  · exact ⟨hend x hx, ⟨j, hj, hy.symm⟩, hcov⟩

omit [Fintype V] in
/-- **Every arc of the relation is introduced in the tree of a root**: the two ends of an arc
are ancestor and descendant. -/
theorem arcsTree_cov (hS : IsSched parent S) (cov : V → V → Bool)
    (hasym : ∀ x y, cov x y = true → cov y x = false)
    (hcomp : ∀ x y, cov x y = true → Anc parent x y ∨ Anc parent y x) {x y : V}
    (hxy : cov x y = true) :
    ∃ i ∈ roots v0 S, arcsTree v0 S cov i x y = true := by
  have hne : x ≠ y := fun h => by
    rw [h] at hxy
    rw [hasym y y hxy] at hxy
    exact Bool.noConfusion hxy
  rcases hcomp x y hxy with hanc | hanc
  · -- y is an ancestor of x: the arc is introduced at the position of x
    obtain ⟨a, hmem⟩ := sched_entry_of_mem (hS.total x)
    have hy : y ∈ a := by
      rcases chain_of_anc (hS.chain _ hmem) hanc with h | h
      · exact absurd h (Ne.symm hne)
      · exact h
    obtain ⟨j, hj, hv, ha⟩ := idx_of_entry (v0 := v0) hS hmem
    have harc : arcsAt v0 S cov j x y = true := by
      simp only [arcsAt, Bool.and_eq_true, Bool.or_eq_true_iff, Bool.and_eq_true,
        decide_eq_true_eq, hv, ha, hy, hxy, and_true, true_or]
    obtain ⟨i, hi, hjt⟩ := mem_tree_roots hS hj
    exact ⟨i, hi, (bigOr_true _ x y).2 ⟨_, List.mem_map.2 ⟨j, hjt, rfl⟩, harc⟩⟩
  · -- x is an ancestor of y: the arc is introduced at the position of y
    obtain ⟨b, hmemy⟩ := sched_entry_of_mem (hS.total y)
    have hx : x ∈ b := by
      rcases chain_of_anc (hS.chain _ hmemy) hanc with h | h
      · exact absurd h hne
      · exact h
    obtain ⟨j, hj, hv, hb⟩ := idx_of_entry (v0 := v0) hS hmemy
    have harc : arcsAt v0 S cov j x y = true := by
      simp only [arcsAt, Bool.and_eq_true, Bool.or_eq_true_iff, Bool.and_eq_true,
        decide_eq_true_eq, hv, hb, hx, hxy, and_true, or_true]
    obtain ⟨i, hi, hjt⟩ := mem_tree_roots hS hj
    exact ⟨i, hi, (bigOr_true _ x y).2 ⟨_, List.mem_map.2 ⟨j, hjt, rfl⟩, harc⟩⟩

end Roots



/-! ### The programme computes the optimum -/

section Opt

variable {V : Type*} [DecidableEq V] [Fintype V]
variable (wt : V × V → ℕ)

variable {parent : V → Option V} {S : Schedule V} {v0 : V}

/-- The weight of a selection when it is realized for `cov`, and zero otherwise. -/
noncomputable def weightIf (cov S : V → V → Bool) : ℕ :=
  @ite _ (∃ lam, Real cov S lam) (Classical.propDecidable _) (selectionWeight wt S) 0

/-- The greatest weight of a selection realized for a relation of arcs. -/
noncomputable def maxSel (cov : V → V → Bool) : ℕ := Finset.sup Finset.univ (weightIf wt cov)

theorem le_maxSel {cov : V → V → Bool} {S : V → V → Bool} {lam : V → ℕ} (h : Real cov S lam) :
    selectionWeight wt S ≤ maxSel wt cov := by
  refine le_trans (le_of_eq (ite_eq_left (c := ∃ lam, Real cov S lam) (t := selectionWeight wt S) (e := 0)
    (h := Classical.propDecidable _) ⟨lam, h⟩).symm) ?_
  exact Finset.le_sup (f := weightIf wt cov) (b := S) (Finset.mem_univ _)

theorem maxSel_le {cov : V → V → Bool} {m : ℕ} (h : ∀ S lam, Real cov S lam → selectionWeight wt S ≤ m) :
    maxSel wt cov ≤ m := by
  refine Finset.sup_le ?_
  intro S _
  show weightIf wt cov S ≤ m
  unfold weightIf
  split
  · rename_i hreal
    obtain ⟨lam, hreal⟩ := hreal
    exact h S lam hreal
  · exact Nat.zero_le _

omit [Fintype V] in
/-- An arc is introduced in one tree only: two trees of roots sharing an arc are the same
tree. -/
theorem arcsTree_inj_root (hS : IsSched parent S) {i i' : ℕ} (hi : i ∈ roots v0 S)
    (hi' : i' ∈ roots v0 S) (cov : V → V → Bool) {x y : V}
    (h : arcsTree v0 S cov i x y = true) (h' : arcsTree v0 S cov i' x y = true) : i = i' := by
  obtain ⟨⟨k, hk, hkx⟩, -, -⟩ := arcsTree_ends hS hi cov h
  obtain ⟨⟨k', hk', hkx'⟩, -, -⟩ := arcsTree_ends hS hi' cov h'
  have hkk' : k = k' := vtx_inj hS (mem_tree.1 hk).1 (mem_tree.1 hk').1 (hkx.trans hkx'.symm)
  exact tree_roots_disjoint hS hi hi' hk (hkk' ▸ hk')

/-- A selection cut along a relation of arcs. -/
def piece (S E : V → V → Bool) : V → V → Bool := fun x y => S x y && E x y

omit [DecidableEq V] [Fintype V] in
theorem piece_true {S E : V → V → Bool} {x y : V} :
    piece S E x y = true ↔ S x y = true ∧ E x y = true := by
  simp [piece]

omit [DecidableEq V] [Fintype V] in
/-- A piece that fails on an arc of the relation fails on the selection. -/
theorem piece_false {S E : V → V → Bool} {x y : V} (hE : E x y = true) (h : piece S E x y = false) :
    S x y = false := by
  rcases Bool.and_eq_false_iff.1 h with h1 | h2
  · exact h1
  · rw [hE] at h2
    exact Bool.noConfusion h2

/-- The arcs of the trees of the roots of a list. -/
def arcsRoots (v0 : V) (S : Schedule V) (cov : V → V → Bool) (rs : List ℕ) : V → V → Bool :=
  bigOr (rs.map (arcsTree v0 S cov))

omit [Fintype V] in
theorem arcsRoots_true (v0 : V) (S : Schedule V) (cov : V → V → Bool) (rs : List ℕ) (x y : V) :
    arcsRoots v0 S cov rs x y = true ↔ ∃ i ∈ rs, arcsTree v0 S cov i x y = true := by
  unfold arcsRoots
  rw [bigOr_true]
  constructor
  · rintro ⟨E, hE, h⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hE
    exact ⟨i, hi, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨_, List.mem_map.2 ⟨i, hi, rfl⟩, h⟩

omit [DecidableEq V] [Fintype V] in
theorem roots_nodup (v0 : V) (S : Schedule V) : (roots v0 S).Nodup := (List.nodup_range).filter _

/-- **A selection covered by the trees of a list of distinct roots is the disjoint union of
its pieces.** -/
theorem weight_split (hS : IsSched parent S) (cov : V → V → Bool) (rs : List ℕ) :
    rs.Nodup → (∀ i ∈ rs, i ∈ roots v0 S) → ∀ R : V → V → Bool,
      (∀ x y, R x y = true → ∃ i ∈ rs, arcsTree v0 S cov i x y = true) →
      selectionWeight wt R = (rs.map fun i => selectionWeight wt (piece R (arcsTree v0 S cov i))).sum := by
  induction rs with
  | nil =>
      intro _ _ R hcov
      have h0 : selectionWeight wt R = 0 := by
        refine weight_eq_zero wt fun x y => Bool.eq_false_iff.2 fun hs => ?_
        obtain ⟨i, hi, -⟩ := hcov x y hs
        exact absurd hi List.not_mem_nil
      simp [h0]
  | cons i rs ih =>
      intro hnd hroots R hcov
      have hni : i ∉ rs := (List.nodup_cons.1 hnd).1
      have hdisj : ∀ x y, arcsTree v0 S cov i x y = true → arcsRoots v0 S cov rs x y = false := by
        intro x y h1
        refine Bool.eq_false_iff.2 fun h2 => ?_
        obtain ⟨i', hi', h1'⟩ := (arcsRoots_true _ _ _ _ _ _).1 h2
        have hinj := arcsTree_inj_root hS (hroots i List.mem_cons_self)
          (hroots i' (List.mem_cons_of_mem _ hi')) cov h1 h1'
        exact hni (hinj ▸ hi')
      have hsplit : selectionWeight wt R = selectionWeight wt (piece R (arcsTree v0 S cov i)) +
          selectionWeight wt (piece R (arcsRoots v0 S cov rs)) := by
        refine weight_union wt (fun x y => ?_) ?_
        · constructor
          · intro hs
            obtain ⟨j, hj, hjxy⟩ := hcov x y hs
            rcases List.mem_cons.1 hj with rfl | hj
            · exact Or.inl (piece_true.2 ⟨hs, hjxy⟩)
            · exact Or.inr (piece_true.2 ⟨hs, (arcsRoots_true _ _ _ _ _ _).2 ⟨j, hj, hjxy⟩⟩)
          · rintro (h1 | h2)
            · exact (piece_true.1 h1).1
            · exact (piece_true.1 h2).1
        · intro x y h1
          rw [piece_true] at h1
          rw [piece, hdisj x y h1.2, Bool.and_false]
      have hih : selectionWeight wt (piece R (arcsRoots v0 S cov rs)) =
          (rs.map fun j =>
            selectionWeight wt (piece (piece R (arcsRoots v0 S cov rs)) (arcsTree v0 S cov j))).sum := by
        refine ih (List.nodup_cons.1 hnd).2 (fun j hj => hroots j (List.mem_cons_of_mem _ hj)) _ ?_
        intro x y hs
        obtain ⟨h, ha⟩ := piece_true.1 hs
        obtain ⟨j, hj, ha⟩ := (arcsRoots_true _ _ _ _ _ _).1 ha
        exact ⟨j, hj, ha⟩
      have hpcard : ∀ j ∈ rs,
          selectionWeight wt (piece (piece R (arcsRoots v0 S cov rs)) (arcsTree v0 S cov j)) =
            selectionWeight wt (piece R (arcsTree v0 S cov j)) := by
        intro j hj
        congr 1
        funext x y
        refine bool_eq_of_iff ?_
        simp only [piece_true]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩
          exact ⟨⟨h1, (arcsRoots_true _ _ _ _ _ _).2 ⟨j, hj, h3⟩⟩, h3⟩
      rw [hsplit, List.map_cons, List.sum_cons, hih,
        List.map_congr_left (fun j hj => hpcard j hj)]

/-- **Every selection inside the relation is the disjoint union of its pieces along the trees
of the roots.** -/
theorem weight_split_roots (hS : IsSched parent S) (cov : V → V → Bool)
    (hasym : ∀ x y, cov x y = true → cov y x = false)
    (hcomp : ∀ x y, cov x y = true → Anc parent x y ∨ Anc parent y x)
    (R : V → V → Bool) (hsub : ∀ x y, R x y = true → cov x y = true) :
    selectionWeight wt R = ((roots v0 S).map fun i => selectionWeight wt (piece R (arcsTree v0 S cov i))).sum :=
  weight_split wt hS cov (roots v0 S) (roots_nodup v0 S) (fun _ hi => hi) R
    (fun x y hs => arcsTree_cov hS cov hasym hcomp (hsub x y hs))

end Opt

/-! ### The two bounds -/

section Bounds

variable {V : Type*} [DecidableEq V] [Fintype V]
variable (wt : V × V → ℕ)

variable {parent : V → Option V} {S : Schedule V} {v0 : V}

/-- **Every realized selection is below the programme.** Its piece in the tree of each root is
realized for the tree's arcs, and the table of the root covers it. -/
theorem weight_le_run (hS : IsSched parent S) (cov : V → V → Bool)
    (hasym : ∀ x y, cov x y = true → cov y x = false)
    (hcomp : ∀ x y, cov x y = true → Anc parent x y ∨ Anc parent y x)
    (U : ℕ → List State) (hU : ∀ b s, s ∈ U b ↔ s ∈ allStates b)
    {R : V → V → Bool} {lam : V → ℕ} (h : Real cov R lam) :
    selectionWeight wt R ≤ weightedRun wt U cov v0 S := by
  rw [run_eq]
  have hroot : ∀ i ∈ roots v0 S,
      selectionWeight wt (piece R (arcsTree v0 S cov i)) ≤
        maxList (((weightedStore wt U cov v0 S).getD i []).map Prod.snd) := by
    intro i hi
    have hsub : ∀ x y, arcsTree v0 S cov i x y = true → cov x y = true :=
      fun x y ha => (arcsTree_ends hS hi cov ha).2.2
    have hreal : Real (arcsTree v0 S cov i) (piece R (arcsTree v0 S cov i)) lam :=
      ⟨fun x y ha => (piece_true.1 ha).2,
        fun x y z hy hz => h.2.1 x y z ((piece_true.1 hy).1) ((piece_true.1 hz).1),
        fun x y z hy hz => h.2.2.1 x y z ((piece_true.1 hy).1) ((piece_true.1 hz).1),
        fun x y ha => ⟨fun hs => (h.2.2.2 x y (hsub x y ha)).1 ((piece_true.1 hs).1),
          fun hs => (h.2.2.2 x y (hsub x y ha)).2 (piece_false ha hs)⟩⟩
    obtain ⟨w, hw, hle⟩ := (store_correct wt U hU cov hasym hS i (roots_pos hi)).cover _ _ hreal
    exact le_trans hle (le_maxList_of_mem ((List.mem_map).2 ⟨_, hw, rfl⟩))
  rw [weight_split_roots wt hS cov hasym hcomp R h.1]
  exact List.sum_le_sum hroot

/-- A sum over a list of indices with at most one nonzero term. -/
theorem list_sum_unique : ∀ (l : List ℕ) (f : ℕ → ℕ) (i : ℕ), l.Nodup → i ∈ l →
    (∀ j ∈ l, j ≠ i → f j = 0) → (l.map f).sum = f i
  | [], _, _, _, hi, _ => absurd hi List.not_mem_nil
  | a :: l, f, i, hnd, hi, h0 => by
      have hz : ∀ (l' : List ℕ), (∀ j ∈ l', f j = 0) → (l'.map f).sum = 0 := by
        intro l'
        induction l' with
        | nil => intro _; rfl
        | cons a l' ih =>
            intro h
            rw [List.map_cons, List.sum_cons, h a List.mem_cons_self, zero_add]
            exact ih fun j hj => h j (List.mem_cons_of_mem _ hj)
      rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.1 hi with rfl | hi
      · rw [hz l (fun j hj => h0 j (List.mem_cons_of_mem _ hj) (fun h =>
            (List.nodup_cons.1 hnd).1 (h ▸ hj))), add_zero]
      · have hai : a ≠ i := fun h => (List.nodup_cons.1 hnd).1 (h ▸ hi)
        rw [h0 a List.mem_cons_self hai, zero_add]
        exact list_sum_unique l f i (List.nodup_cons.1 hnd).2 hi
          (fun j hj hne => h0 j (List.mem_cons_of_mem _ hj) hne)

/-- **The programme is below the greatest weight of a realized selection**, when the relation
has a labeling strictly increasing on all its arcs. The selections that attain the maxima of
the roots' tables are united, and each vertex is labeled by the labeling of its own tree. -/
theorem run_le_maxSel (hS : IsSched parent S) (cov : V → V → Bool)
    (hasym : ∀ x y, cov x y = true → cov y x = false)
    (hcomp : ∀ x y, cov x y = true → Anc parent x y ∨ Anc parent y x)
    (l0 : V → ℕ) (hl0 : ∀ x y, cov x y = true → l0 x < l0 y)
    (U : ℕ → List State) (hU : ∀ b s, s ∈ U b ↔ s ∈ allStates b) :
    weightedRun wt U cov v0 S ≤ maxSel wt cov := by
  classical
  rw [run_eq]
  -- the empty selection is realized for the arcs of every tree: no table is empty
  have hempty : ∀ i ∈ roots v0 S, Real (arcsTree v0 S cov i) (fun _ _ => false) l0 := by
    intro i hi
    have hsub : ∀ x y, arcsTree v0 S cov i x y = true → cov x y = true :=
      fun x y ha => (arcsTree_ends hS hi cov ha).2.2
    exact ⟨fun _ _ ha => Bool.noConfusion ha, fun _ _ _ ha _ => Bool.noConfusion ha,
      fun _ _ _ ha _ => Bool.noConfusion ha,
      fun x y ha => ⟨fun hs => Bool.noConfusion hs, fun _ => hl0 x y (hsub x y ha)⟩⟩
  have hne : ∀ i ∈ roots v0 S, ((weightedStore wt U cov v0 S).getD i []).map Prod.snd ≠ [] := by
    intro i hi hnil
    obtain ⟨w, hw, -⟩ := (store_correct wt U hU cov hasym hS i (roots_pos hi)).cover _ _ (hempty i hi)
    have hmem : w ∈ ((weightedStore wt U cov v0 S).getD i []).map Prod.snd :=
      (List.mem_map).2 ⟨_, hw, rfl⟩
    rw [hnil] at hmem
    exact absurd hmem List.not_mem_nil
  have hex : ∀ i : ℕ, ∃ R' lam', i ∈ roots v0 S →
      Real (arcsTree v0 S cov i) R' lam' ∧
        maxList (((weightedStore wt U cov v0 S).getD i []).map Prod.snd) ≤ selectionWeight wt R' := by
    intro i
    by_cases hi : i ∈ roots v0 S
    · have hw := maxList_mem (hne i hi)
      obtain ⟨e, he, heq⟩ := List.mem_map.1 hw
      obtain ⟨R', lam', hreal, hle, -⟩ :=
        (store_correct wt U hU cov hasym hS i (roots_pos hi)).real e he
      refine ⟨R', lam', fun _ => ⟨hreal, ?_⟩⟩
      rw [← heq]
      exact hle
    · exact ⟨fun _ _ => false, l0, fun h => absurd h hi⟩
  choose R' lam' hR' hle using hex
  -- the union of the selections, and the labeling of the tree of each vertex
  set Ru : V → V → Bool := fun x y => decide (∃ i ∈ roots v0 S, R' i x y = true) with hRu
  set lu : V → ℕ := fun x =>
    ((roots v0 S).map fun i => if x ∈ (tree v0 S i).map (vtx v0 S) then lam' i x else 0).sum with hlu
  have hvert : ∀ (i : ℕ) (hi : i ∈ roots v0 S) {k : ℕ} (hk : k ∈ tree v0 S i) (i' : ℕ)
      (hi' : i' ∈ roots v0 S), vtx v0 S k ∈ (tree v0 S i').map (vtx v0 S) → i = i' := by
    intro i hi k hk i' hi' hmem
    obtain ⟨k', hk', hkx⟩ := List.mem_map.1 hmem
    have hkk' : k = k' := vtx_inj hS (mem_tree.1 hk).1 (mem_tree.1 hk').1 hkx.symm
    exact tree_roots_disjoint hS hi hi' hk (hkk' ▸ hk')
  have hlu' : ∀ (i : ℕ) (hi : i ∈ roots v0 S) {k : ℕ} (hk : k ∈ tree v0 S i),
      lu (vtx v0 S k) = lam' i (vtx v0 S k) := by
    intro i hi k hk
    have hmemk : vtx v0 S k ∈ (tree v0 S i).map (vtx v0 S) := List.mem_map.2 ⟨k, hk, rfl⟩
    have hsingle : ((roots v0 S).map fun i =>
        if vtx v0 S k ∈ (tree v0 S i).map (vtx v0 S) then lam' i (vtx v0 S k) else 0).sum =
        lam' i (vtx v0 S k) := by
      refine (list_sum_unique _ _ i (roots_nodup v0 S) hi ?_).trans ?_
      · intro b hb hne
        split
        · rename_i hmem
          exact absurd (hvert i hi hk b hb hmem).symm hne
        · rfl
      · split
        · rfl
        · rename_i hmem
          exact absurd hmemk hmem
    exact hsingle
  -- the arcs of the relation lie each in a single tree
  have hkey : ∀ x y, cov x y = true → ∃ i ∈ roots v0 S, arcsTree v0 S cov i x y = true ∧
      Ru x y = R' i x y ∧ lu x = lam' i x ∧ lu y = lam' i y := by
    intro x y hxy
    obtain ⟨i, hi, harcs⟩ := arcsTree_cov hS cov hasym hcomp hxy
    obtain ⟨⟨k, hk, hkx⟩, ⟨k', hk', hky⟩, -⟩ := arcsTree_ends hS hi cov harcs
    have huniq : ∀ i' ∈ roots v0 S, R' i' x y = true → i' = i := fun i' hi' h' =>
      arcsTree_inj_root hS hi' hi cov ((hR' i' hi').1 x y h') harcs
    refine ⟨i, hi, harcs, ?_, ?_, ?_⟩
    · show decide (∃ i' ∈ roots v0 S, R' i' x y = true) = R' i x y
      by_cases hs : R' i x y = true
      · rw [hs]
        exact decide_eq_true ⟨i, hi, hs⟩
      · rw [Bool.eq_false_iff.2 hs]
        refine decide_eq_false fun h => ?_
        obtain ⟨i', hi', hsi⟩ := h
        rw [huniq i' hi' hsi] at hsi
        exact hs hsi
    · rw [← hkx]
      exact hlu' i hi hk
    · rw [← hky]
      exact hlu' i hi hk'
  have hsub : ∀ x y, Ru x y = true → cov x y = true := by
    intro x y h
    rw [hRu] at h
    obtain ⟨i, hi, hsi⟩ := decide_eq_true_iff.1 h
    exact (arcsTree_ends hS hi cov ((hR' i hi).1 x y hsi)).2.2
  have hmem' : ∀ x y, Ru x y = true → ∃ i ∈ roots v0 S, R' i x y = true := by
    intro x y h
    rw [hRu] at h
    simp only [decide_eq_true_eq] at h
    exact h
  have hreal : Real cov Ru lu := by
    refine ⟨hsub, ?_, ?_, ?_⟩
    · intro x y z hy hz
      obtain ⟨i, hi, hsi⟩ := hmem' x y hy
      obtain ⟨i', hi', hsi'⟩ := hmem' x z hz
      obtain ⟨⟨k, hk, hkx⟩, -, -⟩ := arcsTree_ends hS hi cov ((hR' i hi).1 x y hsi)
      obtain ⟨⟨k', hk', hkx'⟩, -, -⟩ := arcsTree_ends hS hi' cov ((hR' i' hi').1 x z hsi')
      have hkk' : k = k' :=
        vtx_inj hS (mem_tree.1 hk).1 (mem_tree.1 hk').1 (hkx.trans hkx'.symm)
      have hii' : i = i' := tree_roots_disjoint hS hi hi' hk (hkk' ▸ hk')
      rw [← hii'] at hi' hsi'
      exact (hR' i hi').2.1 x y z hsi hsi'
    · intro x y z hy hz
      obtain ⟨i, hi, hsi⟩ := hmem' y x hy
      obtain ⟨i', hi', hsi'⟩ := hmem' z x hz
      obtain ⟨-, ⟨k, hk, hky⟩, -⟩ := arcsTree_ends hS hi cov ((hR' i hi).1 y x hsi)
      obtain ⟨-, ⟨k', hk', hkz⟩, -⟩ := arcsTree_ends hS hi' cov ((hR' i' hi').1 z x hsi')
      have hkk' : k = k' :=
        vtx_inj hS (mem_tree.1 hk).1 (mem_tree.1 hk').1 (hky.trans hkz.symm)
      have hii' : i = i' := tree_roots_disjoint hS hi hi' hk (hkk' ▸ hk')
      rw [← hii'] at hi' hsi'
      exact (hR' i hi').2.2.1 x y z hsi hsi'
    · intro x y hxy
      obtain ⟨i, hi, harcs, hRuxy, hlx, hly⟩ := hkey x y hxy
      rw [hRuxy, hlx, hly]
      exact (hR' i hi).2.2.2 x y harcs
  -- the pieces of the union are the selections of the trees
  have hpiece : ∀ i ∈ roots v0 S,
      selectionWeight wt (piece Ru (arcsTree v0 S cov i)) = selectionWeight wt (R' i) := by
    intro i hi
    congr 1
    refine rel_eq_of_true_iff fun x y => ?_
    simp only [piece_true]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨i', hi', hsi⟩ := hmem' x y h1
      have hii' : i' = i :=
        arcsTree_inj_root hS hi' hi cov ((hR' i' hi').1 x y hsi) h2
      rw [hii'] at hsi
      exact hsi
    · intro h
      exact ⟨decide_eq_true ⟨i, hi, h⟩, (hR' i hi).1 x y h⟩
  have hcard : ((roots v0 S).map fun i => selectionWeight wt (R' i)).sum = selectionWeight wt Ru := by
    rw [weight_split_roots wt hS cov hasym hcomp Ru hsub]
    exact congrArg List.sum (List.map_congr_left fun i hi => (hpiece i hi).symm)
  exact le_trans (List.sum_le_sum hle) (le_trans (le_of_eq hcard) (le_maxSel wt hreal))

/-- **The programme computes the greatest weight of a realized selection.** -/
theorem run_eq_maxSel (hS : IsSched parent S) (cov : V → V → Bool)
    (hasym : ∀ x y, cov x y = true → cov y x = false)
    (hcomp : ∀ x y, cov x y = true → Anc parent x y ∨ Anc parent y x)
    (l0 : V → ℕ) (hl0 : ∀ x y, cov x y = true → l0 x < l0 y)
    (U : ℕ → List State) (hU : ∀ b s, s ∈ U b ↔ s ∈ allStates b) (v0 : V) :
    weightedRun wt U cov v0 S = maxSel wt cov :=
  le_antisymm (run_le_maxSel wt hS cov hasym hcomp l0 hl0 U hU)
    (maxSel_le wt fun _ _ h => weight_le_run wt hS cov hasym hcomp U hU h)

end Bounds

/-! ### The covers of a strict order -/

section Covers

variable {V : Type*} [DecidableEq V] [Fintype V]

omit [DecidableEq V] in
theorem coversB_asym {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt] :
    ∀ x y, coversB lt x y = true → coversB lt y x = false := by
  intro x y hxy
  cases hyx : coversB lt y x with
  | false => rfl
  | true =>
      obtain ⟨h1, -⟩ := (coversB_eq_true lt).1 hxy
      obtain ⟨h2, -⟩ := (coversB_eq_true lt).1 hyx
      exact absurd (trans_of lt h1 h2) (irrefl_of lt x)

/-- The positions in a linear extension label the covers of a strict order strictly. -/
theorem coversB_labelable {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt] :
    ∃ l0 : V → ℕ, ∀ x y, coversB lt x y = true → l0 x < l0 y := by
  obtain ⟨w, hw⟩ := exts_nonempty (lt := lt)
  refine ⟨fun x => w.idxOf x, fun x y hxy => ?_⟩
  obtain ⟨hxy', -⟩ := (coversB_eq_true lt).1 hxy
  have hpw := (mem_exts.1 hw).2.2
  have hmem : ∀ x : V, x ∈ w := fun x => ((mem_exts.1 hw).2.1 x).2 (mem_univ x)
  have hget : ∀ x : V, w[w.idxOf x]'(idxOf_lt_length (hmem x)) = x := fun x =>
    List.idxOf_get (idxOf_lt_length (hmem x))
  by_contra hcon
  have hne : w.idxOf x ≠ w.idxOf y := fun h => by
    have hxx := (List.idxOf_inj (hmem x)).1 h
    rw [hxx] at hxy'
    exact absurd hxy' (irrefl_of lt y)
  have hlt' : w.idxOf y < w.idxOf x :=
    Nat.lt_of_le_of_ne (Nat.le_of_not_gt hcon) (Ne.symm hne)
  have hp := (List.pairwise_iff_getElem.1 hpw) (w.idxOf y) (w.idxOf x)
    (idxOf_lt_length (hmem y)) (idxOf_lt_length (hmem x)) hlt'
  rw [hget x, hget y] at hp
  exact hp hxy'

/-- The greatest size of a selection realized for the covers of a strict order is the
greatest number of bumps of a linear extension. -/
theorem maxSel_coversB {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt] :
    maxSel (fun _ => 1) (coversB lt) = maxBumps (R := lt) univ := by
  refine le_antisymm (maxSel_le _ fun R lam h => by
    simpa [selectionWeight, cardRel] using
     (
    cardRel_le_maxBumps (lt := lt) (S := R) ⟨h.1, h.2.1, h.2.2.1, lam, h.2.2.2⟩)) ?_
  obtain ⟨R, hF, hcard⟩ := exists_feasible_of_maxBumps (lt := lt)
  obtain ⟨lam, hlab⟩ := hF.2.2.2
  rw [← hcard]
  simpa [selectionWeight, cardRel] using le_maxSel (fun _ => 1) (S := R) (lam := lam)
    (cov := coversB lt) ⟨hF.1, hF.2.1, hF.2.2.1, hlab⟩

variable {parent : V → Option V} {S : Schedule V}

/-- **The programme computes the greatest number of bumps.** On a schedule of an elimination
forest of the covers of a strict order (the two ends of every cover are ancestor and
descendant), the programme's value is the greatest number of bumps of a linear extension. -/
theorem run_eq_maxBumps {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt]
    (hcomp : ∀ x y, coversB lt x y = true → Anc parent x y ∨ Anc parent y x)
    (hS : IsSched parent S) (v0 : V) :
    run allStates (coversB lt) v0 S = maxBumps (R := lt) univ := by
  obtain ⟨l0, hl0⟩ := coversB_labelable (lt := lt)
  have h1 : run allStates (coversB lt) v0 S = maxSel (fun _ => 1) (coversB lt) :=
    run_eq_maxSel (fun _ => 1) hS _ coversB_asym hcomp l0 hl0 allStates (fun _ _ => Iff.rfl) v0
  rw [h1]
  exact maxSel_coversB

/-- The scheduled programme attains the greatest actual bump weight, even when
some arcs carry zero weight. The extension here is existential. -/
theorem weightedRun_optimal {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt]
    (wt : V × V → ℕ)
    (hcomp : ∀ x y, coversB lt x y = true → Anc parent x y ∨ Anc parent y x)
    (hS : IsSched parent S) (v0 : V) :
    ∃ u, u ∈ exts lt univ ∧
      weightedRun wt allStates (coversB lt) v0 S = selectionWeight wt (selOf lt (posUnder u)) ∧
      ∀ v ∈ exts lt univ, selectionWeight wt (selOf lt (posUnder v)) ≤
        weightedRun wt allStates (coversB lt) v0 S := by
  obtain ⟨l0, hl0⟩ := coversB_labelable (lt := lt)
  rw [run_eq_maxSel wt hS _ coversB_asym hcomp l0 hl0 allStates (fun _ _ => Iff.rfl) v0]
  obtain ⟨u, hu, hf, best, bound⟩ := weighted_optimum lt wt
  obtain ⟨lam, hl⟩ := hf.2.2.2
  have eq : maxSel wt (coversB lt) = selectionWeight wt (selOf lt (posUnder u)) :=
    le_antisymm (maxSel_le wt fun R f h => bound R ⟨h.1, h.2.1, h.2.2.1, f, h.2.2.2⟩)
      (le_maxSel wt (lam := lam) ⟨hf.1, hf.2.1, hf.2.2.1, hl⟩)
  exact ⟨u, hu, eq, fun v hv => (best v hv).trans_eq eq.symm⟩

end Covers

end HasseJump
