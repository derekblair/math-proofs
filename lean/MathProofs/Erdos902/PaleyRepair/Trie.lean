import Mathlib.Data.List.Basic

/-!
# Counting tries for the profile check

A `Trie` stores a multiset of bit patterns (`List Bool`) by their counts. `Z t g` is the
number of stored patterns lying pointwise below `g`, where missing bits read as `false`.
`checkZ tab d t s` searches the patterns `g` of length `d` in order, pruning once a whole
subtree fits under the table. It is the kernel-evaluated half of the profile bound, and
`checkZ_sound` states what a successful run proves: every `g` with fewer than `16 - s`
ones satisfies `Z t g ≤ tab[s + #ones(g)]`.

The functions that the kernel evaluates (`mergeLeaf`, `merge`, `total`, `insert`, `build`,
`checkZ`) are written with explicit recursors, which the kernel reduces several times
faster than compiled structural recursion. Their equations hold by `rfl`.
-/

namespace PaleyRepair

/-- A binary trie of counts, indexed by bit patterns. -/
inductive Trie where
  | nil : Trie
  | leaf : ℕ → Trie
  | node : Trie → Trie → Trie

namespace Trie

/-- `le p g`: the pattern `p` lies pointwise below `g`, missing bits of `g` reading `false`. -/
def le : List Bool → List Bool → Bool
  | [], _ => true
  | b :: p, [] => !b && le p []
  | b :: p, c :: g => (!b || c) && le p g

/-- The number of patterns stored in `t` that lie below `g`. -/
def Z : Trie → List Bool → ℕ
  | nil, _ => 0
  | leaf n, _ => n
  | node t0 _, [] => Z t0 []
  | node t0 t1, b :: g => Z t0 g + (if b then Z t1 g else 0)

/-! ### Kernel-evaluated operations -/

/-- Add `m` at the all-`false` pattern. -/
noncomputable def mergeLeaf (m : ℕ) (t : Trie) : Trie :=
  Trie.rec (motive := fun _ => Trie) (leaf m) (fun n => leaf (Nat.add m n))
    (fun _ t1 ih0 _ => node ih0 t1) t

/-- The pointwise sum of two tries. -/
noncomputable def merge (a : Trie) : Trie → Trie :=
  Trie.rec (motive := fun _ => Trie → Trie) (fun b => b) (fun m b => mergeLeaf m b)
    (fun a0 a1 ih0 ih1 b => Trie.rec (motive := fun _ => Trie) (node a0 a1)
      (fun n => node (mergeLeaf n a0) a1) (fun b0 b1 _ _ => node (ih0 b0) (ih1 b1)) b) a

/-- The total count stored in a trie. -/
noncomputable def total (t : Trie) : ℕ :=
  Trie.rec (motive := fun _ => ℕ) 0 (fun n => n) (fun _ _ i0 i1 => Nat.add i0 i1) t

/-- Insert one copy of the pattern `p`. -/
noncomputable def insert (p : List Bool) : Trie → Trie :=
  List.rec (motive := fun _ => Trie → Trie) (fun t => mergeLeaf 1 t)
    (fun b _ ih t => cond b
      (Trie.rec (motive := fun _ => Trie) (node nil (ih nil)) (fun n => node (leaf n) (ih nil))
        (fun t0 t1 _ _ => node t0 (ih t1)) t)
      (Trie.rec (motive := fun _ => Trie) (node (ih nil) nil) (fun n => node (ih (leaf n)) nil)
        (fun t0 t1 _ _ => node (ih t0) t1) t)) p

/-- The trie of a list of patterns. -/
noncomputable def build (ps : List (List Bool)) : Trie :=
  List.rec (motive := fun _ => Trie) nil (fun p _ ih => insert p ih) ps

/-- Search all patterns of length `d` (with `s` ones already chosen) for one whose count
exceeds the table; `true` means none does. Subtrees whose total fits under `tab[s]`, and
branches with at least 16 ones, are pruned. -/
noncomputable def checkZ (tab : List ℕ) (d : ℕ) : Trie → ℕ → Bool :=
  Nat.rec (motive := fun _ => Trie → ℕ → Bool)
    (fun t s => Nat.ble 16 s || Nat.ble (total t) (tab.getD s 0))
    (fun _ ih t s => Nat.ble 16 s || Nat.ble (total t) (tab.getD s 0) ||
      Trie.rec (motive := fun _ => Bool) true (fun _ => false)
        (fun t0 t1 _ _ => ih t0 s && ih (merge t0 t1) (s + 1)) t) d

/-! ### Equations -/

theorem mergeLeaf_nil (m : ℕ) : mergeLeaf m nil = leaf m := rfl
theorem mergeLeaf_leaf (m n : ℕ) : mergeLeaf m (leaf n) = leaf (m + n) := rfl
theorem mergeLeaf_node (m : ℕ) (t0 t1 : Trie) :
    mergeLeaf m (node t0 t1) = node (mergeLeaf m t0) t1 := rfl

theorem merge_nil (b : Trie) : merge nil b = b := rfl
theorem merge_leaf (m : ℕ) (b : Trie) : merge (leaf m) b = mergeLeaf m b := rfl
theorem merge_node_nil (a0 a1 : Trie) : merge (node a0 a1) nil = node a0 a1 := rfl
theorem merge_node_leaf (a0 a1 : Trie) (n : ℕ) :
    merge (node a0 a1) (leaf n) = node (mergeLeaf n a0) a1 := rfl
theorem merge_node_node (a0 a1 b0 b1 : Trie) :
    merge (node a0 a1) (node b0 b1) = node (merge a0 b0) (merge a1 b1) := rfl

theorem total_nil : total nil = 0 := rfl
theorem total_leaf (n : ℕ) : total (leaf n) = n := rfl
theorem total_node (t0 t1 : Trie) : total (node t0 t1) = total t0 + total t1 := rfl

theorem insert_nil (t : Trie) : insert [] t = mergeLeaf 1 t := rfl
theorem insert_true_nil (p : List Bool) : insert (true :: p) nil = node nil (insert p nil) := rfl
theorem insert_true_leaf (p : List Bool) (n : ℕ) :
    insert (true :: p) (leaf n) = node (leaf n) (insert p nil) := rfl
theorem insert_true_node (p : List Bool) (t0 t1 : Trie) :
    insert (true :: p) (node t0 t1) = node t0 (insert p t1) := rfl
theorem insert_false_nil (p : List Bool) : insert (false :: p) nil = node (insert p nil) nil :=
  rfl
theorem insert_false_leaf (p : List Bool) (n : ℕ) :
    insert (false :: p) (leaf n) = node (insert p (leaf n)) nil := rfl
theorem insert_false_node (p : List Bool) (t0 t1 : Trie) :
    insert (false :: p) (node t0 t1) = node (insert p t0) t1 := rfl

theorem build_nil : build [] = nil := rfl
theorem build_cons (p : List Bool) (ps : List (List Bool)) :
    build (p :: ps) = insert p (build ps) := rfl

theorem checkZ_zero (tab : List ℕ) (t : Trie) (s : ℕ) :
    checkZ tab 0 t s = (Nat.ble 16 s || Nat.ble (total t) (tab.getD s 0)) := rfl
theorem checkZ_succ_nil (tab : List ℕ) (d s : ℕ) :
    checkZ tab (d + 1) nil s = (Nat.ble 16 s || Nat.ble (total nil) (tab.getD s 0) || true) :=
  rfl
theorem checkZ_succ_leaf (tab : List ℕ) (d n s : ℕ) :
    checkZ tab (d + 1) (leaf n) s =
      (Nat.ble 16 s || Nat.ble (total (leaf n)) (tab.getD s 0) || false) := rfl
theorem checkZ_succ_node (tab : List ℕ) (d s : ℕ) (t0 t1 : Trie) :
    checkZ tab (d + 1) (node t0 t1) s =
      (Nat.ble 16 s || Nat.ble (total (node t0 t1)) (tab.getD s 0) ||
        (checkZ tab d t0 s && checkZ tab d (merge t0 t1) (s + 1))) := rfl

/-! ### Semantics -/

theorem Z_mergeLeaf (m : ℕ) (t : Trie) (g : List Bool) : Z (mergeLeaf m t) g = m + Z t g := by
  induction t generalizing g with
  | nil => simp [mergeLeaf_nil, Z]
  | leaf n => simp [mergeLeaf_leaf, Z]
  | node t0 t1 ih0 _ =>
    cases g with
    | nil => simp [mergeLeaf_node, Z, ih0]
    | cons b g => simp [mergeLeaf_node, Z, ih0, Nat.add_assoc]

theorem Z_merge (a b : Trie) (g : List Bool) : Z (merge a b) g = Z a g + Z b g := by
  induction a generalizing b g with
  | nil => simp [merge_nil, Z]
  | leaf m => simp [merge_leaf, Z_mergeLeaf, Z]
  | node a0 a1 ih0 ih1 =>
    cases b with
    | nil => simp [merge_node_nil, Z]
    | leaf n =>
      cases g with
      | nil => simp [merge_node_leaf, Z, Z_mergeLeaf, Nat.add_comm]
      | cons c g =>
        simp only [merge_node_leaf, Z, Z_mergeLeaf]
        omega
    | node b0 b1 =>
      cases g with
      | nil => simp [merge_node_node, Z, ih0]
      | cons c g =>
        simp only [merge_node_node, Z, ih0, ih1]
        split_ifs <;> omega

theorem Z_le_total (t : Trie) (g : List Bool) : Z t g ≤ total t := by
  induction t generalizing g with
  | nil => simp [Z, total_nil]
  | leaf n => simp [Z, total_leaf]
  | node t0 t1 ih0 ih1 =>
    rw [total_node]
    cases g with
    | nil => exact Nat.le_trans (ih0 []) (Nat.le_add_right _ _)
    | cons b g =>
      simp only [Z]
      have h0 := ih0 g
      have h1 := ih1 g
      split_ifs <;> omega

theorem Z_insert (p : List Bool) (t : Trie) (g : List Bool) :
    Z (insert p t) g = Z t g + (if le p g then 1 else 0) := by
  induction p generalizing t g with
  | nil => simp [insert_nil, Z_mergeLeaf, le, Nat.add_comm]
  | cons b p ih =>
    cases b <;> cases t <;> cases g <;>
      simp only [insert_true_nil, insert_true_leaf, insert_true_node, insert_false_nil,
        insert_false_leaf, insert_false_node, Z, le, ih, Bool.not_true, Bool.not_false,
        Bool.false_or, Bool.true_or, Bool.true_and, Bool.false_and] <;>
      split_ifs <;> (try simp_all) <;> omega

theorem Z_build (ps : List (List Bool)) (g : List Bool) :
    Z (build ps) g = ps.countP fun p => le p g := by
  induction ps with
  | nil => simp [build_nil, Z]
  | cons p ps ih =>
    rw [build_cons, Z_insert, ih, List.countP_cons]

/-- **Soundness of the profile search.** If `checkZ tab d t s` succeeds and `tab` is monotone
on `0, …, 15`, then every pattern `g` of length at most `d` with `s + #ones(g) < 16`
satisfies `Z t g ≤ tab[s + #ones(g)]`. -/
theorem checkZ_sound (tab : List ℕ)
    (hmono : ∀ i j, i ≤ j → j < 16 → tab.getD i 0 ≤ tab.getD j 0) :
    ∀ (d : ℕ) (t : Trie) (s : ℕ), checkZ tab d t s = true →
      ∀ g : List Bool, g.length ≤ d → s + g.count true < 16 →
        Z t g ≤ tab.getD (s + g.count true) 0 := by
  -- the two pruning rules
  have prune : ∀ (t : Trie) (s : ℕ) (g : List Bool),
      (Nat.ble 16 s || Nat.ble (total t) (tab.getD s 0)) = true →
      s + g.count true < 16 → Z t g ≤ tab.getD (s + g.count true) 0 := by
    intro t s g h hs
    rw [Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq] at h
    rcases h with h | h
    · omega
    · exact Nat.le_trans (Z_le_total t g) (Nat.le_trans h (hmono _ _ (Nat.le_add_right _ _) hs))
  intro d
  induction d with
  | zero =>
    intro t s h g _ hs
    rw [checkZ_zero] at h
    exact prune t s g h hs
  | succ d ih =>
    intro t s h g hg hs
    cases t with
    | nil => simp [Z]
    | leaf n =>
      rw [checkZ_succ_leaf, Bool.or_false] at h
      exact prune _ s g h hs
    | node t0 t1 =>
      rw [checkZ_succ_node, Bool.or_eq_true] at h
      rcases h with h | h
      · exact prune _ s g h hs
      rw [Bool.and_eq_true] at h
      cases g with
      | nil => exact ih t0 s h.1 [] (Nat.zero_le _) hs
      | cons b g =>
        simp only [List.length_cons] at hg
        cases b with
        | false =>
          simp only [List.count_cons, Z] at hs ⊢
          simpa using ih t0 s h.1 g (by omega) (by simpa using hs)
        | true =>
          simp only [List.count_cons, Z, ite_true] at hs ⊢
          rw [← Z_merge]
          have := ih (merge t0 t1) (s + 1) h.2 g (by omega) (by simp at hs; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1] using this

end Trie

end PaleyRepair
