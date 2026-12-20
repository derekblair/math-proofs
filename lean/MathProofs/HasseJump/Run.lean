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

end HasseJump
