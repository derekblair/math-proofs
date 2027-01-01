import MathProofs.HasseJump.BagGuideBranch

/-! # The deletion tree of the second guide test

The second test seeks a set `S` of at most `t` names, off `2t+1` protected marks `Y`,
whose residual component at every protected mark has at most `p` vertices. Its
deletion tree starts from the empty set. At a node `X` it stops when no protected
mark off `X` has a residual component with more than `p` vertices. Otherwise it
grows a connected set of `p+1` vertices from such a mark inside its component and
branches on the unprotected members of the set that are not yet deleted. Every
solution deletes one of them, so the branches cover every solution, and every
branch deletes one more name. The budget `t` bounds the visited nodes by
`(t+1)(p+1)^t`.

A grown set only requires the links from the mark to the other members; with two
or more members it is a spread set of [BagGuideBranch](BagGuideBranch.lean) in a
symmetric graph. Every solution then deletes an unprotected member of it.
-/

namespace HasseJump.Frontier.Detour.Guide
open Finset Detour

variable {n p : ℕ} {G : Fin n → Fin n → Bool} {Y S Z X : Area n} {y : Fin n}

/-- The part of a route up to one of its interior vertices is a route from the
same start to that vertex. -/
theorem Route.prefix {t v : Fin n} {xs : List (Fin n)} (r : Route G t v xs) {w : Fin n}
    (h : w ∈ xs) : ∃ l, Route G w v l ∧ ∀ z ∈ l, z ∈ xs := by
  induction r with
  | edge => simp at h
  | @step v x xs e _ ih =>
    rcases List.mem_cons.mp h with eq | m
    · subst eq
      exact ⟨[], .edge e, by simp⟩
    · obtain ⟨l, route, sub⟩ := ih m
      exact ⟨x :: l, .step e route, List.forall_mem_cons.mpr
        ⟨List.mem_cons_self, fun z hz => List.mem_cons_of_mem _ (sub z hz)⟩⟩

/-- A route from a start in `Z` to a target off `Z` has a first edge leaving `Z`. -/
theorem Route.exit {t v : Fin n} {xs : List (Fin n)} (r : Route G t v xs) {Z : Area n}
    (hv : v ∈ Z) (ht : t ∉ Z) : ∃ z ∈ Z, ∃ w ∉ Z, G z w = true ∧ (w ∈ xs ∨ w = t) := by
  revert hv
  induction r with
  | edge e => intro hv; exact ⟨_, hv, t, ht, e, Or.inr rfl⟩
  | @step v x xs e _ ih =>
    intro hv
    by_cases hx : x ∈ Z
    · obtain ⟨z, hz, w, hw, edge, pos⟩ := ih hx
      exact ⟨z, hz, w, hw, edge, pos.elim (fun h => Or.inl (List.mem_cons_of_mem _ h)) Or.inr⟩
    · exact ⟨_, hv, x, hx, e, Or.inl List.mem_cons_self⟩

/-- A set grown from `y`: every other member is reachable from `y` through the set. -/
def Grown (G : Fin n → Fin n → Bool) (Z : Area n) (y : Fin n) : Prop :=
  y ∈ Z ∧ ∀ z ∈ Z, z ≠ y → Link G Z y z

/-- A grown set smaller than the residual component of `y` grows by one vertex of
that component, along an edge from the set. -/
theorem Grown.step (g : Grown G Z y) (lt : Z.card < (sideOf G univ X y).card) :
    ∃ w ∈ sideOf G univ X y, w ∉ Z ∧ ∃ z ∈ Z, G z w = true := by
  obtain ⟨w, hwC, hwZ⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  obtain ⟨hwI, rel⟩ := Detour.mem_sideOf.mp hwC
  rcases rel with eq | link
  · exact (hwZ (eq ▸ g.1)).elim
  · obtain ⟨xs, r, ok⟩ := link
    obtain ⟨z, hz, w', hw'Z, edge, pos⟩ := Route.exit r g.1 hwZ
    refine ⟨w', ?_, hw'Z, z, hz, edge⟩
    have w'I : w' ∈ univ \ X := by
      rcases pos with h | h
      · exact ok w' h
      · rw [h]; exact hwI
    refine Detour.mem_sideOf.mpr ⟨w'I, Or.inr ?_⟩
    rcases pos with h | h
    · obtain ⟨l, route, sub⟩ := Route.prefix r h
      exact ⟨l, route, fun u hu => ok u (sub u hu)⟩
    · rw [h]
      exact ⟨xs, r, ok⟩

/-- `p+1` vertices can be grown from `y` off `X` when the residual component of `y`
has more than `p` vertices. -/
theorem Grown.exists (yoff : y ∉ X) (big : p < (sideOf G univ X y).card) :
    ∃ Z, Grown G Z y ∧ Z.card = p+1 ∧ Z ⊆ univ \ X := by
  induction p with
  | zero =>
    refine ⟨{y}, ⟨mem_singleton_self _, fun z hz ne => (ne (mem_singleton.mp hz)).elim⟩,
      card_singleton _, ?_⟩
    intro v hv
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_singleton.mp hv) ▸ yoff⟩
  | succ p ih =>
    obtain ⟨Z, g, card, inside⟩ := ih (by omega)
    obtain ⟨w, hwC, hwZ, z, hz, edge⟩ := g.step (by rw [card]; exact big)
    refine ⟨insert w Z, ⟨mem_insert_of_mem g.1, fun v hv ne => ?_⟩, by
      rw [card_insert_of_notMem hwZ, card], ?_⟩
    · rcases mem_insert.mp hv with eq | hvZ
      · subst eq
        by_cases hzy : z = y
        · rw [hzy] at edge
          exact Link.edge edge
        · exact ((g.2 z hz hzy).trans (Link.edge edge) hz).mono (subset_insert _ _)
      · exact (g.2 v hvZ ne).mono (subset_insert _ _)
    · intro v hv
      rcases mem_insert.mp hv with eq | hvZ
      · rw [eq]
        exact (Detour.mem_sideOf.mp hwC).1
      · exact inside hvZ

/-- A grown set with two members is a spread set in a symmetric graph. -/
theorem Grown.spread (sym : ∀ u v, G u v = G v u) (g : Grown G Z y) (two : 2 ≤ Z.card) :
    Spread G Z y := by
  obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.1 two
  have member : ∃ w ∈ Z, w ≠ y := by
    by_cases hay : a = y
    · exact ⟨b, hb, fun h => hne (hay.trans h.symm)⟩
    · exact ⟨a, ha, hay⟩
  obtain ⟨w, hwZ, hwy⟩ := member
  refine ⟨g.1, fun z hz => ?_⟩
  by_cases hzy : z = y
  · rw [hzy]
    exact (g.2 w hwZ hwy).trans ((g.2 w hwZ hwy).flip sym) hwZ
  · exact g.2 z hz hzy

/-- A finder of the deletion tree: it reports the unprotected part of a set of
`p+1` vertices grown from a protected mark off `X` whose residual component is too
large, and it reports something whenever there is such a mark. -/
structure Grows (G : Fin n → Fin n → Bool) (Y : Area n) (p : ℕ) (find : Finder n) : Prop where
  reports : ∀ X P, find X = some P → ∃ y ∈ Y, y ∉ X ∧ ∃ Z, Spread G Z y ∧ Z.card = p+1 ∧
    Z ⊆ univ \ X ∧ P = Z \ Y ∧ p < (sideOf G univ X y).card
  detects : ∀ X, (∃ y ∈ Y, y ∉ X ∧ p < (sideOf G univ X y).card) → find X ≠ none

/-- The finder of the deletion tree. -/
noncomputable def deleteFind (G : Fin n → Fin n → Bool) (Y : Area n) (p : ℕ) : Finder n :=
  fun X =>
    if ∃ y ∈ Y, y ∉ X ∧ p < (sideOf G univ X y).card then
      some ((Classical.epsilon fun Z : Area n =>
        ∃ y ∈ Y, y ∉ X ∧ Grown G Z y ∧ Z.card = p+1 ∧ Z ⊆ univ \ X ∧
          p < (sideOf G univ X y).card) \ Y)
    else none

theorem deleteFind_grows (sym : ∀ u v, G u v = G v u) (pos : 0 < p) :
    Grows G Y p (deleteFind G Y p) := by
  have sat : ∀ X, (∃ y ∈ Y, y ∉ X ∧ p < (sideOf G univ X y).card) →
      ∃ Z, ∃ y ∈ Y, y ∉ X ∧ Grown G Z y ∧ Z.card = p+1 ∧ Z ⊆ univ \ X ∧
        p < (sideOf G univ X y).card := by
    intro X ⟨y, hy, hoff, big⟩
    obtain ⟨Z, g, card, inside⟩ := Grown.exists hoff big
    exact ⟨Z, y, hy, hoff, g, card, inside, big⟩
  constructor
  · intro X P e
    by_cases h : ∃ y ∈ Y, y ∉ X ∧ p < (sideOf G univ X y).card
    · rw [deleteFind, ite_eq_left h] at e
      obtain ⟨y, hy, hoff, g, card, inside, big⟩ := Classical.epsilon_spec (sat X h)
      exact ⟨y, hy, hoff, _, g.spread sym (by rw [card]; omega), card, inside,
        (Option.some.inj e).symm, big⟩
    · rw [deleteFind, ite_eq_right h] at e
      simp at e
  · intro X h
    rw [deleteFind, ite_eq_left h]
    simp

theorem Grows.bounded {find : Finder n} (grows : Grows G Y p find) : Bounded find (p+1) := by
  intro X P e
  obtain ⟨_, _, _, Z, _, card, _, Pdef, _⟩ := grows.reports X P e
  rw [Pdef]
  exact (card_le_card Finset.sdiff_subset).trans_eq card

/-- The candidates of the deletion tree avoid the protected marks, and so does
every set it returns from a start that avoids them. -/
theorem Grows.avoids {find : Finder n} (grows : Grows G Y p find) : ∀ k X S,
    S ∈ search find k X → (∀ x ∈ X, x ∉ Y) → ∀ x ∈ S, x ∉ Y := by
  intro k
  induction k with
  | zero =>
    intro X S mem avoid x hx
    cases e : find X with
    | none =>
      have only : S = X := by simpa only [search, e, mem_singleton] using mem
      subst only
      exact avoid x hx
    | some P => simp [search, e] at mem
  | succ k ih =>
    intro X S mem avoid x hx
    cases e : find X with
    | none =>
      have only : S = X := by simpa only [search, e, mem_singleton] using mem
      subst only
      exact avoid x hx
    | some P =>
      rw [search, e] at mem
      obtain ⟨w, hw, branch⟩ := mem_biUnion.mp mem
      obtain ⟨_, _, _, _, _, _, _, Pdef, _⟩ := grows.reports X P e
      refine ih (insert w X) S branch (fun z hz => ?_) x hx
      rcases mem_insert.mp hz with eq | hzX
      · subst eq
        rw [Pdef] at hw
        exact (mem_sdiff.mp (mem_sdiff.mp hw).1).2
      · exact avoid z hzX

/-- A set returned from a start that avoids the marks is a solution of the second
test. -/
theorem Grows.sound {find : Finder n} (grows : Grows G Y p find) {k X S}
    (mem : S ∈ search find k X) (avoid : ∀ x ∈ X, x ∉ Y) :
    Solution G Y S p ∧ S.card ≤ X.card + k := by
  have off := grows.avoids k X S mem avoid
  obtain ⟨_, size, stop⟩ := Detour.sound mem
  refine ⟨⟨fun y hy hs => off y hs hy, fun y hy => ?_⟩, size⟩
  by_contra big
  exact grows.detects S ⟨y, hy, fun h => off y h hy, Nat.not_le.mp big⟩ stop

/-- Every solution is covered: from a subset that avoids the marks, the deletion
tree returns within the budget a solution that stays inside the given one. -/
theorem Grows.complete {find : Finder n} (grows : Grows G Y p find) (sol : Solution G Y S p) :
    ∀ k X, X ⊆ S → S.card ≤ X.card + k → (∀ x ∈ X, x ∉ Y) →
      ∃ S' ∈ search find k X, Solution G Y S' p ∧ S' ⊆ S := by
  intro k
  induction k with
  | zero =>
    intro X sub room avoid
    cases e : find X with
    | none =>
      have mem : X ∈ search find 0 X := by simp [search, e]
      exact ⟨X, mem, (grows.sound mem avoid).1, sub⟩
    | some P =>
      exfalso
      obtain ⟨y, hy, _, _, _, _, _, _, big⟩ := grows.reports X P e
      rw [eq_of_subset_of_card_le sub (by omega)] at big
      exact (Nat.not_lt.mpr (sol.2 y hy)) big
  | succ k ih =>
    intro X sub room avoid
    cases e : find X with
    | none =>
      have mem : X ∈ search find (k+1) X := by simp [search, e]
      exact ⟨X, mem, (grows.sound mem avoid).1, sub⟩
    | some P =>
      obtain ⟨y, hy, _, Z, spread, card, inside, Pdef, _⟩ := grows.reports X P e
      obtain ⟨w, hwZ, hwY, hwS⟩ := spread.must_delete (by rw [card]) sol hy
      have hwX : w ∉ X := fun h => (mem_sdiff.mp (inside hwZ)).2 h
      obtain ⟨S', mem, sol', subS⟩ := ih (insert w X) (insert_subset hwS sub)
        (by rw [card_insert_of_notMem hwX]; omega) (fun z hz => by
          rcases mem_insert.mp hz with eq | hzX
          · rw [eq]; exact hwY
          · exact avoid z hzX)
      refine ⟨S', ?_, sol', subS⟩
      rw [search, e]
      refine mem_biUnion.mpr ⟨w, ?_, mem⟩
      rw [Pdef]
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hwZ, hwY⟩, hwX⟩

/-- The deletion tree visits at most `(k+1)(p+1)^k` nodes from any start. -/
theorem Grows.visits {find : Finder n} (grows : Grows G Y p find) (k : ℕ) (X : Area n) :
    visits find k X ≤ (k+1)*(p+1)^k :=
  Detour.visits_le grows.bounded (Nat.succ_pos _) k X

/-- The deletion tree returns at most `(p+1)^k` candidates from any start. -/
theorem Grows.card_search {find : Finder n} (grows : Grows G Y p find) (k : ℕ) (X : Area n) :
    (search find k X).card ≤ (p+1)^k :=
  Detour.card_search grows.bounded (Nat.succ_pos _) k X

/-- At budget zero a solution protects no mark. -/
theorem Solution.zero (sol : Solution G Y S 0) : Y = ∅ := by
  by_contra ne
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 ne
  have mem : v ∈ sideOf G univ S v :=
    Detour.mem_sideOf.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, sol.1 v hv⟩, Or.inl rfl⟩
  have bound := sol.2 v hv
  have empty : sideOf G univ S v = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp bound)
  rw [empty] at mem
  exact (Finset.notMem_empty v) mem

end HasseJump.Frontier.Detour.Guide
