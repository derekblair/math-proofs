import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Sym.Sym2

/-!
# Basic definitions for uniquely restricted matchings

Defines matchings, saturated vertex sets, perfect matchings on a vertex subset,
uniquely restricted matchings (URMs), matching weights, and the maximum-weight URM
value `maxWeightURM` on any finite simple graph `G : SimpleGraph V`.
-/

namespace URMTreewidth

open Finset

section Core

variable {V : Type*}

/-- A set of edges `M` is a matching in `G` if every edge of `M` lies in `G` and
distinct edges of `M` share no endpoint. -/
def IsMatching (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v, v ∈ e₁ → v ∉ e₂

/-- The total weight of a matching under an edge-weight function `w`. -/
def matchWeight (w : Sym2 V → ℕ) (M : Finset (Sym2 V)) : ℕ :=
  ∑ e ∈ M, w e

theorem matchWeight_one (M : Finset (Sym2 V)) : matchWeight (fun _ => 1) M = M.card := by
  simp [matchWeight]

theorem IsMatching.empty (G : SimpleGraph V) : IsMatching G ∅ :=
  ⟨by simp, by simp⟩

theorem IsMatching.subset {G : SimpleGraph V} {M₁ M₂ : Finset (Sym2 V)}
    (hM : IsMatching G M₂) (hsub : M₁ ⊆ M₂) : IsMatching G M₁ :=
  ⟨fun e he => hM.1 e (hsub he), fun e₁ h₁ e₂ h₂ => hM.2 e₁ (hsub h₁) e₂ (hsub h₂)⟩

theorem IsMatching.adj {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsMatching G M)
    {u v : V} (h : s(u, v) ∈ M) : G.Adj u v :=
  G.mem_edgeSet.1 (hM.1 _ h)

theorem IsMatching.ne_of_mem {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsMatching G M)
    {u v : V} (h : s(u, v) ∈ M) : u ≠ v :=
  G.ne_of_adj (hM.adj h)

theorem IsMatching.eq_of_mem_mem {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsMatching G M)
    {e₁ e₂ : Sym2 V} (h₁ : e₁ ∈ M) (h₂ : e₂ ∈ M) {v : V} (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) :
    e₁ = e₂ := by
  by_contra hne
  exact hM.2 e₁ h₁ e₂ h₂ hne v hv₁ hv₂

theorem IsMatching.partner_unique {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsMatching G M)
    {v u₁ u₂ : V} (h₁ : s(v, u₁) ∈ M) (h₂ : s(v, u₂) ∈ M) : u₁ = u₂ := by
  have heq := hM.eq_of_mem_mem h₁ h₂ (v := v) (by simp) (by simp)
  rcases Sym2.eq_iff.1 heq with ⟨_, h⟩ | ⟨h, _⟩
  · exact h
  · exact absurd h (hM.ne_of_mem h₂)

end Core

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set of vertices saturated (incident to some edge) by `M`. -/
def satVerts (M : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter fun v => ∃ e ∈ M, v ∈ e

/-- `M` is a perfect matching of the induced subgraph `G[S]` if `M` is a matching in `G`
whose saturated vertex set is exactly `S`. -/
def IsPerfectMatchingOn (G : SimpleGraph V) (S : Finset V) (M : Finset (Sym2 V)) : Prop :=
  IsMatching G M ∧ satVerts M = S

/-- `M` is a uniquely restricted matching (URM) in `G` if `M` is a matching and is the
only perfect matching of `G[satVerts M]`. -/
def IsUniquelyRestricted (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  IsMatching G M ∧ ∀ N, IsPerfectMatchingOn G (satVerts M) N → N = M

@[simp]
theorem mem_satVerts {M : Finset (Sym2 V)} {v : V} :
    v ∈ satVerts M ↔ ∃ e ∈ M, v ∈ e := by
  simp [satVerts]

@[simp]
theorem satVerts_empty : satVerts (∅ : Finset (Sym2 V)) = ∅ := by
  ext v; simp

theorem satVerts_mono {M₁ M₂ : Finset (Sym2 V)} (h : M₁ ⊆ M₂) :
    satVerts M₁ ⊆ satVerts M₂ := by
  intro v hv
  obtain ⟨e, he, hve⟩ := mem_satVerts.1 hv
  exact mem_satVerts.2 ⟨e, h he, hve⟩

theorem satVerts_union (M₁ M₂ : Finset (Sym2 V)) :
    satVerts (M₁ ∪ M₂) = satVerts M₁ ∪ satVerts M₂ := by
  ext v; simp only [mem_satVerts, mem_union]
  constructor
  · rintro ⟨e, he | he, hve⟩
    · exact Or.inl ⟨e, he, hve⟩
    · exact Or.inr ⟨e, he, hve⟩
  · rintro (⟨e, he, hve⟩ | ⟨e, he, hve⟩)
    · exact ⟨e, Or.inl he, hve⟩
    · exact ⟨e, Or.inr he, hve⟩

theorem satVerts_insert_pair {M : Finset (Sym2 V)} {u v : V} :
    satVerts (insert s(u, v) M) = insert u (insert v (satVerts M)) := by
  ext x; simp only [mem_satVerts, mem_insert]
  constructor
  · rintro ⟨e, rfl | he, hxe⟩
    · rcases Sym2.mem_iff.1 hxe with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨e, he, hxe⟩)
  · rintro (rfl | rfl | ⟨e, he, hxe⟩)
    · exact ⟨s(x, v), Or.inl rfl, by simp⟩
    · exact ⟨s(u, x), Or.inl rfl, by simp⟩
    · exact ⟨e, Or.inr he, hxe⟩

theorem IsMatching.exists_partner {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsMatching G M)
    {v : V} (hv : v ∈ satVerts M) : ∃ u, s(v, u) ∈ M ∧ u ≠ v := by
  obtain ⟨e, he, hve⟩ := mem_satVerts.1 hv
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.1 hve with rfl | rfl
    · exact ⟨b, he, (hM.ne_of_mem he).symm⟩
    · rw [Sym2.eq_swap] at he
      exact ⟨a, he, (hM.ne_of_mem he).symm⟩

theorem IsMatching.disjoint_satVerts_sdiff {G : SimpleGraph V} {M₁ M₂ : Finset (Sym2 V)}
    (hM : IsMatching G M₂) (hsub : M₁ ⊆ M₂) :
    Disjoint (satVerts M₁) (satVerts (M₂ \ M₁)) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨e₁, he₁, hve₁⟩ := mem_satVerts.1 hv₁
  obtain ⟨e₂, he₂, hve₂⟩ := mem_satVerts.1 hv₂
  obtain ⟨he₂M, he₂n⟩ := mem_sdiff.1 he₂
  have heq := hM.eq_of_mem_mem (hsub he₁) he₂M hve₁ hve₂
  exact he₂n (heq ▸ he₁)

theorem IsMatching.satVerts_erase {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsMatching G M)
    {u v : V} (he : s(u, v) ∈ M) :
    satVerts (M.erase s(u, v)) = ((satVerts M).erase u).erase v := by
  ext x
  simp only [mem_satVerts, mem_erase]
  constructor
  · rintro ⟨e, ⟨hne, heM⟩, hxe⟩
    refine ⟨?_, ?_, e, heM, hxe⟩
    · rintro rfl; exact hM.2 e heM s(u, x) he hne x hxe (by simp)
    · rintro rfl; exact hM.2 e heM s(x, v) he hne x hxe (by simp)
  · rintro ⟨hxv, hxu, e, heM, hxe⟩
    refine ⟨e, ⟨?_, heM⟩, hxe⟩
    rintro rfl
    rcases Sym2.mem_iff.1 hxe with rfl | rfl
    · exact hxu rfl
    · exact hxv rfl

theorem IsMatching.card_satVerts {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsMatching G M) :
    (satVerts M).card = 2 * M.card := by
  induction M using Finset.induction_on with
  | empty => simp
  | @insert e M heM ih =>
    have hM' : IsMatching G M := hM.subset (subset_insert e M)
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := hM.ne_of_mem (mem_insert_self _ _)
      have hu : u ∉ satVerts M := fun h => by
        obtain ⟨e', he', hue'⟩ := mem_satVerts.1 h
        have hne : e' ≠ s(u, v) := fun eq => heM (eq ▸ he')
        exact hM.2 e' (mem_insert_of_mem he') s(u, v) (mem_insert_self _ _) hne u hue' (by simp)
      have hv : v ∉ satVerts M := fun h => by
        obtain ⟨e', he', hve'⟩ := mem_satVerts.1 h
        have hne : e' ≠ s(u, v) := fun eq => heM (eq ▸ he')
        exact hM.2 e' (mem_insert_of_mem he') s(u, v) (mem_insert_self _ _) hne v hve' (by simp)
      rw [satVerts_insert_pair, card_insert_of_notMem, card_insert_of_notMem hv, ih hM',
        card_insert_of_notMem heM]
      · omega
      · simp [huv, hu]

theorem IsMatching.union {G : SimpleGraph V} {M₁ M₂ : Finset (Sym2 V)}
    (h₁ : IsMatching G M₁) (h₂ : IsMatching G M₂) (hdisj : Disjoint (satVerts M₁) (satVerts M₂)) :
    IsMatching G (M₁ ∪ M₂) := by
  refine ⟨fun e he => (mem_union.1 he).elim (h₁.1 e) (h₂.1 e), ?_⟩
  intro e₁ he₁ e₂ he₂ hne v hv₁ hv₂
  rcases mem_union.1 he₁ with h1 | h1 <;> rcases mem_union.1 he₂ with h2 | h2
  · exact h₁.2 e₁ h1 e₂ h2 hne v hv₁ hv₂
  · exact Finset.disjoint_left.1 hdisj (mem_satVerts.2 ⟨e₁, h1, hv₁⟩) (mem_satVerts.2 ⟨e₂, h2, hv₂⟩)
  · exact Finset.disjoint_left.1 hdisj (mem_satVerts.2 ⟨e₂, h2, hv₂⟩) (mem_satVerts.2 ⟨e₁, h1, hv₁⟩)
  · exact h₂.2 e₁ h1 e₂ h2 hne v hv₁ hv₂

theorem IsPerfectMatchingOn.even_card {G : SimpleGraph V} {S : Finset V} {M : Finset (Sym2 V)}
    (h : IsPerfectMatchingOn G S M) : Even S.card := by
  rw [← h.2, h.1.card_satVerts]; exact ⟨M.card, by omega⟩

theorem IsPerfectMatchingOn.eq_empty_of_empty {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (h : IsPerfectMatchingOn G ∅ M) : M = ∅ := by
  have hc := h.1.card_satVerts
  rw [h.2, card_empty] at hc
  exact card_eq_zero.1 (by omega)

theorem IsUniquelyRestricted.empty (G : SimpleGraph V) : IsUniquelyRestricted G ∅ :=
  ⟨IsMatching.empty G, fun _ hN =>
    IsPerfectMatchingOn.eq_empty_of_empty (satVerts_empty (V := V) ▸ hN)⟩

theorem IsUniquelyRestricted.subset {G : SimpleGraph V} {M₁ M₂ : Finset (Sym2 V)}
    (hM : IsUniquelyRestricted G M₂) (hsub : M₁ ⊆ M₂) : IsUniquelyRestricted G M₁ := by
  refine ⟨hM.1.subset hsub, fun N₁ hN₁ => ?_⟩
  have hdisj : Disjoint (satVerts N₁) (satVerts (M₂ \ M₁)) := by
    rw [hN₁.2]; exact hM.1.disjoint_satVerts_sdiff hsub
  have hU : IsPerfectMatchingOn G (satVerts M₂) (N₁ ∪ (M₂ \ M₁)) := by
    refine ⟨hN₁.1.union (hM.1.subset sdiff_subset) hdisj, ?_⟩
    rw [satVerts_union, hN₁.2, ← satVerts_union, union_sdiff_of_subset hsub]
  have heq : N₁ ∪ (M₂ \ M₁) = M₂ := hM.2 _ hU
  ext e
  constructor
  · intro heN
    have heM : e ∈ M₂ := heq ▸ mem_union_left _ heN
    by_contra he1
    have hes : e ∈ M₂ \ M₁ := mem_sdiff.2 ⟨heM, he1⟩
    induction e using Sym2.ind with
    | _ u v =>
      exact Finset.disjoint_left.1 hdisj
        (mem_satVerts.2 ⟨s(u, v), heN, Sym2.mem_mk_left u v⟩)
        (mem_satVerts.2 ⟨s(u, v), hes, Sym2.mem_mk_left u v⟩)
  · intro he1
    have heM : e ∈ N₁ ∪ (M₂ \ M₁) := heq.symm ▸ hsub he1
    rcases mem_union.1 heM with h | h
    · exact h
    · exact absurd he1 (mem_sdiff.1 h).2

/-- The finite family of all uniquely restricted matchings in `G`. -/
noncomputable def urmFamily (G : SimpleGraph V) : Finset (Finset (Sym2 V)) := by
  classical
  exact G.edgeFinset.powerset.filter fun M => IsUniquelyRestricted G M

theorem mem_urmFamily {G : SimpleGraph V} {M : Finset (Sym2 V)} :
    M ∈ urmFamily G ↔ IsUniquelyRestricted G M := by
  classical
  simp only [urmFamily, mem_filter, mem_powerset, subset_iff, SimpleGraph.mem_edgeFinset]
  exact ⟨fun h => h.2, fun h => ⟨fun e he => h.1.1 e he, h⟩⟩

/-- The maximum weight of a uniquely restricted matching in `G`. -/
noncomputable def maxWeightURM (G : SimpleGraph V) (w : Sym2 V → ℕ) : ℕ :=
  (urmFamily G).sup (matchWeight w)

/-- The maximum cardinality of a uniquely restricted matching in `G`. -/
noncomputable def maxCardURM (G : SimpleGraph V) : ℕ :=
  maxWeightURM G (fun _ => 1)

theorem matchWeight_le_maxWeightURM {G : SimpleGraph V} {w : Sym2 V → ℕ}
    {M : Finset (Sym2 V)} (hM : IsUniquelyRestricted G M) :
    matchWeight w M ≤ maxWeightURM G w :=
  Finset.le_sup (f := matchWeight w) (mem_urmFamily.2 hM)

theorem exists_urm_eq_maxWeightURM (G : SimpleGraph V) (w : Sym2 V → ℕ) :
    ∃ M, IsUniquelyRestricted G M ∧ matchWeight w M = maxWeightURM G w := by
  have hne : (urmFamily G).Nonempty := ⟨∅, mem_urmFamily.2 (IsUniquelyRestricted.empty G)⟩
  obtain ⟨M, hM, hEq⟩ := Finset.exists_mem_eq_sup (urmFamily G) hne (matchWeight w)
  exact ⟨M, mem_urmFamily.1 hM, hEq.symm⟩

end Finite

end URMTreewidth
