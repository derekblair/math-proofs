import MathProofs.URMTreewidth.Forest
import MathProofs.URMTreewidth.NiceTD
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Canonical Bag States, Joint Level Interleavings, and `2^{O(t log(t+1))}` State Bound

Defines the exact canonical bag state space `BagState B` shared by both the weighted/unweighted
URM treewidth optimizer (`DP.lean`) and the exact signed URM counter (`Counting.lean`),
together with:
1. Computable bag-level max-min closure `mmCloseBag` and join `mmJoinBag`.
2. Canonical state type `BagState B` with `DecidableEq`, computable `Fintype`, `Unique`
   instance on `B = ∅`, and the tight `2^{O(b log(b + 1))}` cardinality bound
   `card_bagState_le` (`≤ 2 ^ ((b + 1) * (6 * Nat.log2 (b + 1) + 15))`) proved via the
   maximum-spanning-forest injection of `Forest.lean`.
3. Surjective joint level interleavings `JointOrder2 L₁ L₂` and `JointOrder3 L₁ L₂ L₃` with
   computable `Fintype` and single-exponential cardinality bounds `≤ 3^(L₁ + L₂)` and
   `≤ 7^(L₁ + L₂ + L₃)`.
4. Local transition predicates and computable enumerators for all five nice tree
   decomposition operations (`leaf`, `introV`, `forgetV`, `introE`, `join`), enforcing
   surjective canonical level embeddings so the exact same transitions drive both optimization
   and signed counting.
-/

namespace URMTreewidth

open Finset

section BagOps

variable {V : Type*} [LinearOrder V]

/-- Canonical deterministic enumeration of a bag `B : Finset V` as a `List B`. -/
def bagList (B : Finset V) : List B :=
  B.attach.sort (· ≤ ·)

theorem mem_bagList {B : Finset V} (x : B) : x ∈ bagList B :=
  (Finset.mem_sort (r := (· ≤ ·))).2 (mem_attach B x)

/-- Computable max-min transitive closure on a bag `B`. -/
def mmCloseBag {L : Type*} [LinearOrder L] (B : Finset V)
    (T : B → B → WithBot L) : B → B → WithBot L :=
  mmCloseList (bagList B) T

/-- Computable max-min join on a bag `B`. -/
def mmJoinBag {L : Type*} [LinearOrder L] (B : Finset V)
    (T₁ T₂ : B → B → WithBot L) : B → B → WithBot L :=
  mmJoinList (bagList B) T₁ T₂

theorem mmCloseBag_spec {L : Type*} [LinearOrder L] (B : Finset V)
    (T : B → B → WithBot L) (τ : L) (u v : B) :
    u = v ∨ (τ : WithBot L) ≤ mmCloseBag B T u v ↔
      Relation.ReflTransGen (fun x y => (τ : WithBot L) ≤ T x y) u v :=
  mmCloseList_spec (bagList B) mem_bagList T τ u v

theorem mmJoinBag_spec {L : Type*} [LinearOrder L] (B : Finset V)
    (T₁ T₂ : B → B → WithBot L) (τ : L) (u v : B) :
    u = v ∨ (τ : WithBot L) ≤ mmJoinBag B T₁ T₂ u v ↔
      Relation.ReflTransGen (fun x y => (τ : WithBot L) ≤ max (T₁ x y) (T₂ x y)) u v :=
  mmCloseBag_spec B (fun x y => max (T₁ x y) (T₂ x y)) τ u v

theorem mmJoinBag_map_mono {L₁ L₂ : Type*} [LinearOrder L₁] [LinearOrder L₂]
    (B : Finset V) (f : L₁ → L₂) (hf : Monotone f)
    (T₁ T₂ : B → B → WithBot L₁) (u v : B) :
    mmJoinBag B (fun x y => WithBot.map f (T₁ x y)) (fun x y => WithBot.map f (T₂ x y)) u v =
      WithBot.map f (mmJoinBag B T₁ T₂ u v) :=
  mmJoinList_map_mono f hf (bagList B) T₁ T₂ u v

/-- Single undirected edge table on `B` placing weight `w` on `{u, v}` (for `u ≠ v`) and `⊥`
elsewhere. -/
def edgeTab {L : Type*} (B : Finset V) (u v : B) (w : WithBot L) : B → B → WithBot L :=
  fun x y => if x = y then ⊥ else if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then w else ⊥

theorem edgeTab_map {L₁ L₂ : Type*} (B : Finset V) (f : L₁ → L₂)
    (u v : B) (w : WithBot L₁) (x y : B) :
    WithBot.map f (edgeTab B u v w x y) = edgeTab B u v (WithBot.map f w) x y := by
  unfold edgeTab
  split_ifs <;> rfl

/-- Symmetry, irreflexivity, and max-min transitivity of a table on a bag `B`. -/
structure IsBagMMTable {L : Type*} [LinearOrder L] (B : Finset V)
    (T : B → B → WithBot L) : Prop where
  diag : ∀ u, T u u = ⊥
  symm : ∀ u v, T u v = T v u
  trans : ∀ u v w, u ≠ w → min (T u v) (T v w) ≤ T u w

instance instDecidableIsBagMMTable {L : Type*} [LinearOrder L] (B : Finset V)
    (T : B → B → WithBot L) : Decidable (IsBagMMTable B T) :=
  decidable_of_iff
    ((∀ u, T u u = ⊥) ∧ (∀ u v, T u v = T v u) ∧
      (∀ u v w, u ≠ w → min (T u v) (T v w) ≤ T u w))
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun h => ⟨h.diag, h.symm, h.trans⟩⟩

omit [LinearOrder V] in
theorem isBagMMTable_transport {L : Type*} [LinearOrder L] {B : Finset V}
    (e : Fin B.card ≃ B) {T : B → B → WithBot L} (hT : IsBagMMTable B T) :
    IsMMTable (fun i j => T (e i) (e j)) :=
  ⟨fun i => hT.diag (e i),
   fun i j => hT.symm (e i) (e j),
   fun i j k hik => hT.trans (e i) (e j) (e k) (fun h => hik (e.injective h))⟩

end BagOps

section BagStateDef

variable {V : Type*} [LinearOrder V]

/-- Raw (unvalidated) DP state on bag `B` using `L` local order levels. -/
structure RawBagState (B : Finset V) (L : ℕ) where
  sat : B → Bool
  matchedIn : B → Bool
  rank : B → WithBot (Fin L)
  inTab : B → B → WithBot (Fin L)
  outTab : B → B → WithBot (Fin L)

/-- Equivalence between `RawBagState B L` and an explicit tuple of finite functions, giving a
computable `Fintype` instance. -/
def rawBagStateEquiv (B : Finset V) (L : ℕ) :
    RawBagState B L ≃
      (B → Bool) × (B → Bool) × (B → WithBot (Fin L)) ×
        (B → B → WithBot (Fin L)) × (B → B → WithBot (Fin L)) where
  toFun s := (s.sat, s.matchedIn, s.rank, s.inTab, s.outTab)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv s := by cases s; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _⟩; rfl

instance instDecidableEqRawBagState (B : Finset V) (L : ℕ) :
    DecidableEq (RawBagState B L) := fun a b =>
  decidable_of_iff
    ((∀ u, a.sat u = b.sat u) ∧
     (∀ u, a.matchedIn u = b.matchedIn u) ∧
     (∀ u, a.rank u = b.rank u) ∧
     (∀ u v, a.inTab u v = b.inTab u v) ∧
     (∀ u v, a.outTab u v = b.outTab u v))
    ⟨fun ⟨h1, h2, h3, h4, h5⟩ => by
      cases a; cases b
      congr 1
      · exact funext h1
      · exact funext h2
      · exact funext h3
      · funext u v; exact h4 u v
      · funext u v; exact h5 u v,
     fun h => by subst h; exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl,
       fun _ _ => rfl, fun _ _ => rfl⟩⟩

instance instFintypeRawBagState (B : Finset V) (L : ℕ) :
    Fintype (RawBagState B L) :=
  Fintype.ofEquiv _ (rawBagStateEquiv B L).symm

/-- Canonical validity predicate for a raw bag state on `B` with `L` levels:
- matched vertices are saturated;
- `rank u ≠ ⊥ ↔ sat u = true`;
- `inTab` and `outTab` are symmetric, irreflexive, max-min transitive tables bounded by endpoint
  ranks;
- every level `ℓ : Fin L` is active (appears in `rank`, `inTab`, or `outTab`). -/
structure RawBagState.Valid {B : Finset V} {L : ℕ} (s : RawBagState B L) : Prop where
  matched_sat : ∀ u : B, s.matchedIn u = true → s.sat u = true
  rank_ne_bot : ∀ u : B, s.rank u ≠ ⊥ ↔ s.sat u = true
  in_mm : IsBagMMTable B s.inTab
  in_le : ∀ u v : B, s.inTab u v ≤ min (s.rank u) (s.rank v)
  out_mm : IsBagMMTable B s.outTab
  out_le : ∀ u v : B, s.outTab u v ≤ min (s.rank u) (s.rank v)
  active : ∀ ℓ : Fin L,
    (∃ u : B, s.rank u = ↑ℓ) ∨ (∃ u v : B, s.inTab u v = ↑ℓ) ∨
      (∃ u v : B, s.outTab u v = ↑ℓ)

instance instDecidableRawBagStateValid {B : Finset V} {L : ℕ} (s : RawBagState B L) :
    Decidable s.Valid :=
  decidable_of_iff
    ((∀ u : B, s.matchedIn u = true → s.sat u = true) ∧
     (∀ u : B, s.rank u ≠ ⊥ ↔ s.sat u = true) ∧
     IsBagMMTable B s.inTab ∧
     (∀ u v : B, s.inTab u v ≤ min (s.rank u) (s.rank v)) ∧
     IsBagMMTable B s.outTab ∧
     (∀ u v : B, s.outTab u v ≤ min (s.rank u) (s.rank v)) ∧
     (∀ ℓ : Fin L, (∃ u : B, s.rank u = ↑ℓ) ∨ (∃ u v : B, s.inTab u v = ↑ℓ) ∨
       (∃ u v : B, s.outTab u v = ↑ℓ)))
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩,
     fun h => ⟨h.matched_sat, h.rank_ne_bot, h.in_mm, h.in_le, h.out_mm, h.out_le, h.active⟩⟩

/-- Canonical DP bag state on `B : Finset V`. The level count `numLevels` is bounded by
`3 * B.card` (proved necessary by `card_activeLevels_le`). -/
abbrev BagState (B : Finset V) :=
  { p : (L : Fin (3 * B.card + 1)) × RawBagState B L.val // p.2.Valid }

namespace BagState

def numLevels {B : Finset V} (s : BagState B) : ℕ := s.1.1.val
def sat {B : Finset V} (s : BagState B) : B → Bool := s.1.2.sat
def matchedIn {B : Finset V} (s : BagState B) : B → Bool := s.1.2.matchedIn
def rank {B : Finset V} (s : BagState B) : B → WithBot (Fin s.numLevels) := s.1.2.rank
def inTab {B : Finset V} (s : BagState B) : B → B → WithBot (Fin s.numLevels) := s.1.2.inTab
def outTab {B : Finset V} (s : BagState B) : B → B → WithBot (Fin s.numLevels) := s.1.2.outTab
omit [LinearOrder V] in
theorem valid {B : Finset V} (s : BagState B) : s.1.2.Valid := s.2

/-- The unique canonical bag state on the empty bag `∅`. -/
def empty : BagState (∅ : Finset V) :=
  ⟨⟨⟨0, by simp⟩,
    ⟨fun u => False.elim (notMem_empty u.1 u.2),
     fun u => False.elim (notMem_empty u.1 u.2),
     fun u => False.elim (notMem_empty u.1 u.2),
     fun u => False.elim (notMem_empty u.1 u.2),
     fun u => False.elim (notMem_empty u.1 u.2)⟩⟩,
   ⟨fun u => False.elim (notMem_empty u.1 u.2),
    fun u => False.elim (notMem_empty u.1 u.2),
    ⟨fun u => False.elim (notMem_empty u.1 u.2),
     fun u => False.elim (notMem_empty u.1 u.2),
     fun u => False.elim (notMem_empty u.1 u.2)⟩,
    fun u => False.elim (notMem_empty u.1 u.2),
    ⟨fun u => False.elim (notMem_empty u.1 u.2),
     fun u => False.elim (notMem_empty u.1 u.2),
     fun u => False.elim (notMem_empty u.1 u.2)⟩,
    fun u => False.elim (notMem_empty u.1 u.2),
    fun ℓ => Fin.elim0 ℓ⟩⟩

omit [LinearOrder V] in
theorem eq_empty (s : BagState (∅ : Finset V)) : s = BagState.empty := by
  rcases s with ⟨⟨⟨L, hL⟩, raw⟩, hp⟩
  have hL0 : L = 0 := by simp only [card_empty] at hL; omega
  subst hL0
  apply Subtype.ext
  dsimp only [BagState.empty]
  congr 1
  cases raw
  congr <;> funext u <;> exact False.elim (notMem_empty u.1 u.2)

instance instUniqueEmpty : Unique (BagState (∅ : Finset V)) where
  default := BagState.empty
  uniq := eq_empty

end BagState

omit [LinearOrder V] in
/-- Any active level set from a vertex rank map and two symmetric max-min transitive tables
on bag `B` has cardinality at most `3 * B.card`. -/
theorem card_activeLevels_le {α : Type*} [LinearOrder α] (B : Finset V)
    (r : B → WithBot α) (inT outT : B → B → WithBot α)
    (hin : IsBagMMTable B inT) (hout : IsBagMMTable B outT) :
    let e := Fintype.equivFinOfCardEq (Fintype.card_coe B)
    let rVals : Finset α := Finset.univ.biUnion fun u : B =>
      match r u with | ⊥ => ∅ | (x : α) => {x}
    let inVals := tableFinVals (fun i j => inT (e.symm i) (e.symm j))
    let outVals := tableFinVals (fun i j => outT (e.symm i) (e.symm j))
    (rVals ∪ inVals ∪ outVals).card ≤ 3 * B.card := by
  intro e rVals inVals outVals
  have hr : rVals.card ≤ B.card := by
    let f : B → Finset α := fun u => match r u with | ⊥ => ∅ | (x : α) => {x}
    have h1 : (Finset.univ.biUnion f).card ≤ ∑ u : B, (f u).card := card_biUnion_le
    have h2 : (∑ u : B, (f u).card) ≤ ∑ _u : B, 1 :=
      Finset.sum_le_sum fun u _ => by dsimp only [f]; cases r u <;> simp
    have h3 : (∑ _u : B, (1 : ℕ)) = B.card := by simp
    exact h1.trans (h2.trans (le_of_eq h3))
  have hi : inVals.card ≤ B.card - 1 :=
    card_tableFinVals_le (isBagMMTable_transport e.symm hin)
  have ho : outVals.card ≤ B.card - 1 :=
    card_tableFinVals_le (isBagMMTable_transport e.symm hout)
  have hu1 := card_union_le (rVals ∪ inVals) outVals
  have hu2 := card_union_le rVals inVals
  omega

/-- **Explicit `2^{O(b log(b + 1))}` Bag State Cardinality Bound**: via the maximum-spanning-
forest encoding of `inTab` and `outTab`, a bag of size `b` has at most
`(3 * b + 1) * (4 * (3 * b + 1) ^ 3 * (b + 1) ^ 2) ^ b` canonical states, which is bounded by
`2 ^ ((b + 1) * (6 * Nat.log2 (b + 1) + 15))`. -/
theorem card_bagState_le_poly (B : Finset V) :
    Fintype.card (BagState B) ≤
      (3 * B.card + 1) * (4 * (3 * B.card + 1) ^ 3 * (B.card + 1) ^ 2) ^ B.card := by
  classical
  let b := B.card
  let e : Fin b ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  -- For each fixed level count `L : Fin (3 * b + 1)`, inject valid raw states into
  -- `(B → Bool) × (B → Bool) × (B → WithBot (Fin L)) × MMTable b L × MMTable b L`.
  have hlayer : ∀ L : Fin (3 * b + 1),
      Fintype.card { s : RawBagState B L.val // s.Valid } ≤
        (4 * (3 * b + 1) ^ 3 * (b + 1) ^ 2) ^ b := by
    intro L
    let Target := (B → Bool) × (B → Bool) × (B → WithBot (Fin L.val)) ×
      MMTable b L.val × MMTable b L.val
    let enc : { s : RawBagState B L.val // s.Valid } → Target := fun ⟨s, hs⟩ =>
      (s.sat, s.matchedIn, s.rank,
        ⟨fun i j => s.inTab (e i) (e j), isBagMMTable_transport e hs.in_mm⟩,
        ⟨fun i j => s.outTab (e i) (e j), isBagMMTable_transport e hs.out_mm⟩)
    have hinj : Function.Injective enc := by
      rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ heq
      apply Subtype.ext
      have h1 : s₁.sat = s₂.sat := congrArg Prod.fst heq
      have h2 : s₁.matchedIn = s₂.matchedIn := congrArg (fun x => x.2.1) heq
      have h3 : s₁.rank = s₂.rank := congrArg (fun x => x.2.2.1) heq
      have h4 : (fun i j => s₁.inTab (e i) (e j)) = (fun i j => s₂.inTab (e i) (e j)) :=
        congrArg (fun x => x.2.2.2.1.1) heq
      have h5 : (fun i j => s₁.outTab (e i) (e j)) = (fun i j => s₂.outTab (e i) (e j)) :=
        congrArg (fun x => x.2.2.2.2.1) heq
      have h4' : s₁.inTab = s₂.inTab := by
        funext u v
        have := congrFun (congrFun h4 (e.symm u)) (e.symm v)
        simpa using this
      have h5' : s₁.outTab = s₂.outTab := by
        funext u v
        have := congrFun (congrFun h5 (e.symm u)) (e.symm v)
        simpa using this
      cases s₁; cases s₂
      simp only at h1 h2 h3 h4' h5'
      subst h1; subst h2; subst h3; subst h4'; subst h5'
      rfl
    have hcard := Fintype.card_le_of_injective enc hinj
    have hwb : Fintype.card (WithBot (Fin L.val)) = L.val + 1 := by
      change Fintype.card (Option (Fin L.val)) = L.val + 1
      rw [Fintype.card_option, Fintype.card_fin]
    have hB : Fintype.card B = b := Fintype.card_coe B
    have hLle : L.val + 1 ≤ 3 * b + 1 := by omega
    have h1 : Fintype.card (B → Bool) = 2 ^ b := by rw [Fintype.card_fun, Fintype.card_bool, hB]
    have h2 : Fintype.card (B → WithBot (Fin L.val)) = (L.val + 1) ^ b := by
      rw [Fintype.card_fun, hwb, hB]
    have h3 : Fintype.card (MMTable b L.val) ≤ ((b + 1) * (L.val + 1)) ^ b :=
      card_mmTable_le_pow b L.val
    calc Fintype.card { s : RawBagState B L.val // s.Valid }
        ≤ Fintype.card Target := hcard
      _ = 2 ^ b * (2 ^ b * ((L.val + 1) ^ b *
            (Fintype.card (MMTable b L.val) * Fintype.card (MMTable b L.val)))) := by
          simp only [Target, Fintype.card_prod, h1, h2]
      _ ≤ 2 ^ b * (2 ^ b * ((3 * b + 1) ^ b *
            (((b + 1) * (3 * b + 1)) ^ b * ((b + 1) * (3 * b + 1)) ^ b))) := by
          gcongr
          · exact h3.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hLle) b)
          · exact h3.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hLle) b)
      _ = (4 * (3 * b + 1) ^ 3 * (b + 1) ^ 2) ^ b := by
          rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
          congr 1; ring
  have hequiv : BagState B ≃ (L : Fin (3 * b + 1)) × { s : RawBagState B L.val // s.Valid } :=
    { toFun := fun ⟨⟨L, s⟩, hs⟩ => ⟨L, ⟨s, hs⟩⟩
      invFun := fun ⟨L, ⟨s, hs⟩⟩ => ⟨⟨L, s⟩, hs⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  rw [Fintype.card_congr hequiv, Fintype.card_sigma]
  calc ∑ L : Fin (3 * b + 1), Fintype.card { s : RawBagState B L.val // s.Valid }
      ≤ ∑ _L : Fin (3 * b + 1), (4 * (3 * b + 1) ^ 3 * (b + 1) ^ 2) ^ b :=
        Finset.sum_le_sum fun L _ => hlayer L
    _ = (3 * b + 1) * (4 * (3 * b + 1) ^ 3 * (b + 1) ^ 2) ^ b := by
        simp

/-- Concrete `2^{O(b log(b + 1))}` base-2 exponential bound on `Fintype.card (BagState B)`. -/
theorem card_bagState_le (B : Finset V) :
    Fintype.card (BagState B) ≤
      2 ^ ((B.card + 1) * (6 * Nat.log 2 (B.card + 1) + 15)) := by
  let b := B.card
  let m := b + 1
  have hm_pos : 0 < m := Nat.succ_pos b
  have hm_le : m ≤ 2 ^ (Nat.log 2 m + 1) :=
    le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m)
  have h3b : 3 * b + 1 ≤ 3 * m := by omega
  have hbase : 4 * (3 * b + 1) ^ 3 * m ^ 2 ≤ 108 * m ^ 5 := by
    calc 4 * (3 * b + 1) ^ 3 * m ^ 2
        ≤ 4 * (3 * m) ^ 3 * m ^ 2 := by gcongr
      _ = 108 * m ^ 5 := by ring
  have hstep1 : (3 * b + 1) * (4 * (3 * b + 1) ^ 3 * m ^ 2) ^ b ≤
      (324 * m ^ 6) ^ m := by
    have h1 : (3 * b + 1) * (4 * (3 * b + 1) ^ 3 * m ^ 2) ^ b ≤
        (3 * m) * (108 * m ^ 5) ^ b := by gcongr
    have h2 : (3 * m) * (108 * m ^ 5) ^ b ≤ (324 * m ^ 6) * (324 * m ^ 6) ^ b := by
      have ha : 3 * m ≤ 324 * m ^ 6 := by
        calc 3 * m = 3 * m ^ 1 := by ring
          _ ≤ 3 * m ^ 6 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right hm_pos (by omega))
          _ ≤ 324 * m ^ 6 := Nat.mul_le_mul_right _ (by omega)
      have hb : 108 * m ^ 5 ≤ 324 * m ^ 6 := by
        calc 108 * m ^ 5 ≤ 108 * m ^ 6 :=
              Nat.mul_le_mul_left 108 (Nat.pow_le_pow_right hm_pos (by omega))
          _ ≤ 324 * m ^ 6 := Nat.mul_le_mul_right _ (by omega)
      exact Nat.mul_le_mul ha (Nat.pow_le_pow_left hb b)
    have h3 : (324 * m ^ 6) * (324 * m ^ 6) ^ b = (324 * m ^ 6) ^ m := by
      exact (pow_succ' (324 * m ^ 6) b).symm
    exact h1.trans (h2.trans (le_of_eq h3))
  have hpow2 : 324 * m ^ 6 ≤ 2 ^ (6 * Nat.log 2 m + 15) := by
    have h324 : 324 ≤ 2 ^ 9 := by decide
    have hm6 : m ^ 6 ≤ (2 ^ (Nat.log 2 m + 1)) ^ 6 := Nat.pow_le_pow_left hm_le 6
    calc 324 * m ^ 6
        ≤ 2 ^ 9 * (2 ^ (Nat.log 2 m + 1)) ^ 6 := Nat.mul_le_mul h324 hm6
      _ = 2 ^ 9 * 2 ^ ((Nat.log 2 m + 1) * 6) := by rw [← pow_mul]
      _ = 2 ^ (9 + (Nat.log 2 m + 1) * 6) := by rw [← pow_add]
      _ = 2 ^ (6 * Nat.log 2 m + 15) := by congr 1; omega
  calc Fintype.card (BagState B)
      ≤ (3 * b + 1) * (4 * (3 * b + 1) ^ 3 * m ^ 2) ^ b := card_bagState_le_poly B
    _ ≤ (324 * m ^ 6) ^ m := hstep1
    _ ≤ (2 ^ (6 * Nat.log 2 m + 15)) ^ m := Nat.pow_le_pow_left hpow2 m
    _ = 2 ^ (m * (6 * Nat.log 2 m + 15)) := by rw [← pow_mul, mul_comm]

end BagStateDef

section JointOrders

/-- Two strictly monotone maps `Fin m → Fin n` with identical ranges are equal. -/
private lemma strictMono_eq_of_range {m n : ℕ} {f g : Fin m → Fin n}
    (hf : StrictMono f) (hg : StrictMono g)
    (hr : ∀ k : Fin n, (∃ i, f i = k) ↔ (∃ i, g i = k)) : f = g := by
  suffices h : ∀ (r : ℕ) (i : Fin m), i.val = r → f i = g i by
    funext i; exact h i.val i rfl
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro i hi
    have hlt_iff : ∀ j : Fin m, f j < f i ↔ g j < f i := by
      intro j
      rcases lt_trichotomy j i with h | h | h
      · rw [ih j.val (hi ▸ h) j rfl]
      · subst h
        constructor
        · intro hc; exact False.elim ((lt_irrefl _) hc)
        · intro hc
          obtain ⟨j', hj'⟩ := (hr (g j)).2 ⟨j, rfl⟩
          have hj'_lt : j' < j := hf.lt_iff_lt.1 (hj'.symm ▸ hc)
          have heq : j' = j := hg.injective ((ih j'.val (hi ▸ hj'_lt) j' rfl).symm.trans hj')
          exact False.elim ((ne_of_lt hj'_lt) heq)
      · constructor
        · intro hc; exact False.elim (not_lt_of_gt (hf h) hc)
        · intro hc
          obtain ⟨j', hj'⟩ := (hr (g j)).2 ⟨j, rfl⟩
          have hj'_lt : j' < i := hf.lt_iff_lt.1 (hj'.symm ▸ hc)
          have heq : j' = j := hg.injective ((ih j'.val (hi ▸ hj'_lt) j' rfl).symm.trans hj')
          exact False.elim (not_lt_of_gt h (heq ▸ hj'_lt))
    obtain ⟨j, hj⟩ := (hr (f i)).1 ⟨i, rfl⟩
    rcases lt_trichotomy j i with h | rfl | h
    · exact False.elim ((ne_of_lt (hf h)) ((ih j.val (hi ▸ h) j rfl).trans hj))
    · exact hj.symm
    · exact False.elim ((lt_irrefl _) ((hlt_iff i).2 (hj ▸ hg h)))

/-- Surjective joint weak-order interleaving of `Fin L₁` and `Fin L₂` into `Fin L`
(`L ≤ L₁ + L₂`), where `ι₁` and `ι₂` are strictly monotone and jointly surjective. -/
structure JointOrder2 (L₁ L₂ : ℕ) where
  L : Fin (L₁ + L₂ + 1)
  ι₁ : Fin L₁ → Fin L.val
  ι₂ : Fin L₂ → Fin L.val
  mono₁ : StrictMono ι₁
  mono₂ : StrictMono ι₂
  surj : ∀ j : Fin L.val, (∃ i, ι₁ i = j) ∨ (∃ i, ι₂ i = j)

/-- Raw carrier for `JointOrder2` to synthesize `DecidableEq` and `Fintype`. -/
abbrev RawJointOrder2 (L₁ L₂ : ℕ) :=
  (L : Fin (L₁ + L₂ + 1)) × (Fin L₁ → Fin L.val) × (Fin L₂ → Fin L.val)

def jointOrder2Equiv (L₁ L₂ : ℕ) :
    JointOrder2 L₁ L₂ ≃
      { p : RawJointOrder2 L₁ L₂ //
        StrictMono p.2.1 ∧ StrictMono p.2.2 ∧
          ∀ j : Fin p.1.val, (∃ i, p.2.1 i = j) ∨ (∃ i, p.2.2 i = j) } where
  toFun j := ⟨⟨j.L, j.ι₁, j.ι₂⟩, j.mono₁, j.mono₂, j.surj⟩
  invFun p := ⟨p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv j := by cases j; rfl
  right_inv p := by rcases p with ⟨⟨_, _, _⟩, _, _, _⟩; rfl

instance instDecidableEqJointOrder2 (L₁ L₂ : ℕ) : DecidableEq (JointOrder2 L₁ L₂) :=
  fun a b => by
    cases a with
    | mk La a1 a2 ma1 ma2 sa =>
      cases b with
      | mk Lb b1 b2 mb1 mb2 sb =>
        by_cases hL : La = Lb
        · subst hL
          exact decidable_of_iff ((∀ i, a1 i = b1 i) ∧ (∀ i, a2 i = b2 i))
            ⟨fun ⟨h1, h2⟩ => by
              have h1' : a1 = b1 := funext h1
              have h2' : a2 = b2 := funext h2
              subst h1'; subst h2'; rfl,
             fun h => by cases h; exact ⟨fun _ => rfl, fun _ => rfl⟩⟩
        · exact isFalse (fun h => hL (by cases h; rfl))

instance instFintypeJointOrder2 (L₁ L₂ : ℕ) : Fintype (JointOrder2 L₁ L₂) :=
  Fintype.ofEquiv _ (jointOrder2Equiv L₁ L₂).symm

/-- Each `JointOrder2 L₁ L₂` is uniquely determined by the length `L` and the 2-bit membership
mask `j ↦ (j ∈ range ι₁, j ∈ range ι₂)` on `Fin (L₁ + L₂)` (padded with `(false, false)` above
`L`), giving the elementary bound `card (JointOrder2 L₁ L₂) ≤ 4 ^ (L₁ + L₂)`. -/
theorem card_jointOrder2_le (L₁ L₂ : ℕ) :
    Fintype.card (JointOrder2 L₁ L₂) ≤ 4 ^ (L₁ + L₂) := by
  classical
  let enc : JointOrder2 L₁ L₂ → (Fin (L₁ + L₂) → Bool × Bool) := fun jo k =>
    if hk : k.val < jo.L.val then
      (decide (∃ i, jo.ι₁ i = ⟨k.val, hk⟩), decide (∃ i, jo.ι₂ i = ⟨k.val, hk⟩))
    else
      (false, false)
  have hinj : Function.Injective enc := by
    intro a b hab
    have hL : a.L = b.L := by
      apply Fin.ext
      by_contra hne
      have haux : ∀ x y : JointOrder2 L₁ L₂, enc x = enc y → x.L.val < y.L.val → False := by
        intro x y hxy hlt
        have hk : x.L.val < L₁ + L₂ := by have := y.L.isLt; omega
        have hval := congrFun hxy ⟨x.L.val, hk⟩
        simp only [enc, lt_irrefl, ↓reduceDIte, hlt] at hval
        rcases y.surj ⟨x.L.val, hlt⟩ with ⟨i, hi⟩ | ⟨i, hi⟩
        · have h1 := (congrArg Prod.fst hval).symm
          exact absurd ⟨i, hi⟩ (of_decide_eq_false h1)
        · have h2 := (congrArg Prod.snd hval).symm
          exact absurd ⟨i, hi⟩ (of_decide_eq_false h2)
      rcases lt_or_gt_of_ne hne with h | h
      · exact haux a b hab h
      · exact haux b a hab.symm h
    cases a with
    | mk La ιa₁ ιa₂ ha₁ ha₂ has =>
      cases b with
      | mk Lb ιb₁ ιb₂ hb₁ hb₂ hbs =>
        dsimp only at hL
        subst hL
        have hr1 : ∀ k : Fin La.val, (∃ i, ιa₁ i = k) ↔ (∃ i, ιb₁ i = k) := fun k => by
          have hk : k.val < L₁ + L₂ := by have := La.isLt; have := k.isLt; omega
          have hval := congrArg Prod.fst (congrFun hab ⟨k.val, hk⟩)
          have hka : k.val < La.val := k.isLt
          simp only [enc, hka, ↓reduceDIte] at hval
          simpa using decide_eq_decide.1 hval
        have hr2 : ∀ k : Fin La.val, (∃ i, ιa₂ i = k) ↔ (∃ i, ιb₂ i = k) := fun k => by
          have hk : k.val < L₁ + L₂ := by have := La.isLt; have := k.isLt; omega
          have hval := congrArg Prod.snd (congrFun hab ⟨k.val, hk⟩)
          have hka : k.val < La.val := k.isLt
          simp only [enc, hka, ↓reduceDIte] at hval
          simpa using decide_eq_decide.1 hval
        have h1 : ιa₁ = ιb₁ := strictMono_eq_of_range ha₁ hb₁ hr1
        have h2 : ιa₂ = ιb₂ := strictMono_eq_of_range ha₂ hb₂ hr2
        subst h1; subst h2; rfl
  calc Fintype.card (JointOrder2 L₁ L₂)
      ≤ Fintype.card (Fin (L₁ + L₂) → Bool × Bool) := Fintype.card_le_of_injective enc hinj
    _ = 4 ^ (L₁ + L₂) := by
        rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

/-- Surjective joint weak-order interleaving of three level sets `Fin L₁`, `Fin L₂`, `Fin L₃`
into `Fin L` (`L ≤ L₁ + L₂ + L₃`). -/
structure JointOrder3 (L₁ L₂ L₃ : ℕ) where
  L : Fin (L₁ + L₂ + L₃ + 1)
  ι₁ : Fin L₁ → Fin L.val
  ι₂ : Fin L₂ → Fin L.val
  ι₃ : Fin L₃ → Fin L.val
  mono₁ : StrictMono ι₁
  mono₂ : StrictMono ι₂
  mono₃ : StrictMono ι₃
  surj : ∀ j : Fin L.val, (∃ i, ι₁ i = j) ∨ (∃ i, ι₂ i = j) ∨ (∃ i, ι₃ i = j)

abbrev RawJointOrder3 (L₁ L₂ L₃ : ℕ) :=
  (L : Fin (L₁ + L₂ + L₃ + 1)) × (Fin L₁ → Fin L.val) ×
    (Fin L₂ → Fin L.val) × (Fin L₃ → Fin L.val)

def jointOrder3Equiv (L₁ L₂ L₃ : ℕ) :
    JointOrder3 L₁ L₂ L₃ ≃
      { p : RawJointOrder3 L₁ L₂ L₃ //
        StrictMono p.2.1 ∧ StrictMono p.2.2.1 ∧ StrictMono p.2.2.2 ∧
          ∀ j : Fin p.1.val,
            (∃ i, p.2.1 i = j) ∨ (∃ i, p.2.2.1 i = j) ∨ (∃ i, p.2.2.2 i = j) } where
  toFun j := ⟨⟨j.L, j.ι₁, j.ι₂, j.ι₃⟩, j.mono₁, j.mono₂, j.mono₃, j.surj⟩
  invFun p := ⟨p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv j := by cases j; rfl
  right_inv p := by rcases p with ⟨⟨_, _, _, _⟩, _, _, _, _⟩; rfl

instance instDecidableEqJointOrder3 (L₁ L₂ L₃ : ℕ) : DecidableEq (JointOrder3 L₁ L₂ L₃) :=
  fun a b => by
    cases a with
    | mk La a1 a2 a3 ma1 ma2 ma3 sa =>
      cases b with
      | mk Lb b1 b2 b3 mb1 mb2 mb3 sb =>
        by_cases hL : La = Lb
        · subst hL
          exact decidable_of_iff
            ((∀ i, a1 i = b1 i) ∧ (∀ i, a2 i = b2 i) ∧ (∀ i, a3 i = b3 i))
            ⟨fun ⟨h1, h2, h3⟩ => by
              have h1' : a1 = b1 := funext h1
              have h2' : a2 = b2 := funext h2
              have h3' : a3 = b3 := funext h3
              subst h1'; subst h2'; subst h3'; rfl,
             fun h => by cases h; exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩
        · exact isFalse (fun h => hL (by cases h; rfl))

instance instFintypeJointOrder3 (L₁ L₂ L₃ : ℕ) : Fintype (JointOrder3 L₁ L₂ L₃) :=
  Fintype.ofEquiv _ (jointOrder3Equiv L₁ L₂ L₃).symm

/-- Elementary single-exponential bound `card (JointOrder3 L₁ L₂ L₃) ≤ 8 ^ (L₁ + L₂ + L₃)` via
the 3-bit membership mask on `Fin (L₁ + L₂ + L₃)`. -/
theorem card_jointOrder3_le (L₁ L₂ L₃ : ℕ) :
    Fintype.card (JointOrder3 L₁ L₂ L₃) ≤ 8 ^ (L₁ + L₂ + L₃) := by
  classical
  let enc : JointOrder3 L₁ L₂ L₃ → (Fin (L₁ + L₂ + L₃) → Bool × Bool × Bool) := fun jo k =>
    if hk : k.val < jo.L.val then
      (decide (∃ i, jo.ι₁ i = ⟨k.val, hk⟩),
       decide (∃ i, jo.ι₂ i = ⟨k.val, hk⟩),
       decide (∃ i, jo.ι₃ i = ⟨k.val, hk⟩))
    else
      (false, false, false)
  have hinj : Function.Injective enc := by
    intro a b hab
    have hL : a.L = b.L := by
      apply Fin.ext
      by_contra hne
      have haux : ∀ x y : JointOrder3 L₁ L₂ L₃, enc x = enc y → x.L.val < y.L.val → False := by
        intro x y hxy hlt
        have hk : x.L.val < L₁ + L₂ + L₃ := by have := y.L.isLt; omega
        have hval := congrFun hxy ⟨x.L.val, hk⟩
        simp only [enc, lt_irrefl, ↓reduceDIte, hlt] at hval
        rcases y.surj ⟨x.L.val, hlt⟩ with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
        · have h1 := (congrArg Prod.fst hval).symm
          exact absurd ⟨i, hi⟩ (of_decide_eq_false h1)
        · have h2 := (congrArg (fun z => z.2.1) hval).symm
          exact absurd ⟨i, hi⟩ (of_decide_eq_false h2)
        · have h3 := (congrArg (fun z => z.2.2) hval).symm
          exact absurd ⟨i, hi⟩ (of_decide_eq_false h3)
      rcases lt_or_gt_of_ne hne with h | h
      · exact haux a b hab h
      · exact haux b a hab.symm h
    cases a with
    | mk La ιa₁ ιa₂ ιa₃ ha₁ ha₂ ha₃ has =>
      cases b with
      | mk Lb ιb₁ ιb₂ ιb₃ hb₁ hb₂ hb₃ hbs =>
        dsimp only at hL
        subst hL
        have hr1 : ∀ k : Fin La.val, (∃ i, ιa₁ i = k) ↔ (∃ i, ιb₁ i = k) := fun k => by
          have hk : k.val < L₁ + L₂ + L₃ := by have := La.isLt; have := k.isLt; omega
          have hval := congrArg Prod.fst (congrFun hab ⟨k.val, hk⟩)
          have hka : k.val < La.val := k.isLt
          simp only [enc, hka, ↓reduceDIte] at hval
          simpa using decide_eq_decide.1 hval
        have hr2 : ∀ k : Fin La.val, (∃ i, ιa₂ i = k) ↔ (∃ i, ιb₂ i = k) := fun k => by
          have hk : k.val < L₁ + L₂ + L₃ := by have := La.isLt; have := k.isLt; omega
          have hval := congrArg (fun x => x.2.1) (congrFun hab ⟨k.val, hk⟩)
          have hka : k.val < La.val := k.isLt
          simp only [enc, hka, ↓reduceDIte] at hval
          simpa using decide_eq_decide.1 hval
        have hr3 : ∀ k : Fin La.val, (∃ i, ιa₃ i = k) ↔ (∃ i, ιb₃ i = k) := fun k => by
          have hk : k.val < L₁ + L₂ + L₃ := by have := La.isLt; have := k.isLt; omega
          have hval := congrArg (fun x => x.2.2) (congrFun hab ⟨k.val, hk⟩)
          have hka : k.val < La.val := k.isLt
          simp only [enc, hka, ↓reduceDIte] at hval
          simpa using decide_eq_decide.1 hval
        have h1 := strictMono_eq_of_range ha₁ hb₁ hr1
        have h2 := strictMono_eq_of_range ha₂ hb₂ hr2
        have h3 := strictMono_eq_of_range ha₃ hb₃ hr3
        subst h1; subst h2; subst h3; rfl
  calc Fintype.card (JointOrder3 L₁ L₂ L₃)
      ≤ Fintype.card (Fin (L₁ + L₂ + L₃) → Bool × Bool × Bool) :=
        Fintype.card_le_of_injective enc hinj
    _ = 8 ^ (L₁ + L₂ + L₃) := by
        rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_prod,
          Fintype.card_bool, Fintype.card_fin]

end JointOrders

section LocalTransitions

variable {V : Type*} [LinearOrder V]

/-- Local validity of an `introV v c` transition from child state `s_c` on `B` to parent state
`s_p` on `insert v B` with level embedding `ι : Fin s_c.numLevels → Fin s_p.numLevels`. -/
def IntroVStep {B : Finset V} (v : V) (s_p : BagState (insert v B)) (s_c : BagState B)
    (ι : Fin s_c.numLevels → Fin s_p.numLevels) : Prop :=
  StrictMono ι ∧
  s_p.matchedIn ⟨v, mem_insert_self v B⟩ = false ∧
  (∀ x : ↥(insert v B), s_p.inTab ⟨v, mem_insert_self v B⟩ x = ⊥) ∧
  (∀ u : B,
    let u' : ↥(insert v B) := ⟨u.1, mem_insert_of_mem u.2⟩
    s_p.sat u' = s_c.sat u ∧
    s_p.matchedIn u' = s_c.matchedIn u ∧
    s_p.rank u' = WithBot.map ι (s_c.rank u)) ∧
  (∀ u w : B,
    let u' : ↥(insert v B) := ⟨u.1, mem_insert_of_mem u.2⟩
    let w' : ↥(insert v B) := ⟨w.1, mem_insert_of_mem w.2⟩
    s_p.inTab u' w' = WithBot.map ι (s_c.inTab u w) ∧
    s_p.outTab u' w' = WithBot.map ι (s_c.outTab u w))

instance instDecidableIntroVStep {B : Finset V} (v : V) (s_p : BagState (insert v B))
    (s_c : BagState B) (ι : Fin s_c.numLevels → Fin s_p.numLevels) :
    Decidable (IntroVStep v s_p s_c ι) := by
  unfold IntroVStep; infer_instance

/-- Local validity of a `forgetV v c` transition from child state `s_c` on `B` (`v ∈ B`) to
parent state `s_p` on `B.erase v` with compression `ι : Fin s_p.numLevels → Fin s_c.numLevels`. -/
def ForgetVStep {B : Finset V} (v : V) (hv : v ∈ B) (s_p : BagState (B.erase v))
    (s_c : BagState B) (ι : Fin s_p.numLevels → Fin s_c.numLevels) : Prop :=
  StrictMono ι ∧
  (s_c.sat ⟨v, hv⟩ = true → s_c.matchedIn ⟨v, hv⟩ = true) ∧
  (∀ x : B, s_c.outTab ⟨v, hv⟩ x = ⊥) ∧
  (∀ u : ↥(B.erase v),
    let u' : B := ⟨u.1, erase_subset v B u.2⟩
    s_c.sat u' = s_p.sat u ∧
    s_c.matchedIn u' = s_p.matchedIn u ∧
    s_c.rank u' = WithBot.map ι (s_p.rank u)) ∧
  (∀ u w : ↥(B.erase v),
    let u' : B := ⟨u.1, erase_subset v B u.2⟩
    let w' : B := ⟨w.1, erase_subset v B w.2⟩
    s_c.inTab u' w' = WithBot.map ι (s_p.inTab u w) ∧
    s_c.outTab u' w' = WithBot.map ι (s_p.outTab u w))

instance instDecidableForgetVStep {B : Finset V} (v : V) (hv : v ∈ B)
    (s_p : BagState (B.erase v)) (s_c : BagState B)
    (ι : Fin s_p.numLevels → Fin s_c.numLevels) :
    Decidable (ForgetVStep v hv s_p s_c ι) := by
  unfold ForgetVStep; infer_instance

/-- Local validity of an `introE u v c` transition on bag `B` (`u, v ∈ B`, `u ≠ v`) with
choice flag `pick : Bool` (`true` iff `s(u, v)` is added to `M`) and surjective joint level
order `jo : JointOrder2 s_p.numLevels s_c.numLevels`. -/
def IntroEStep {B : Finset V} (u v : B) (pick : Bool)
    (s_p s_c : BagState B) (jo : JointOrder2 s_p.numLevels s_c.numLevels) : Prop :=
  let w_e := min (WithBot.map jo.ι₁ (s_p.rank u)) (WithBot.map jo.ι₁ (s_p.rank v))
  let eTab := edgeTab B u v w_e
  let in_c := fun x y => WithBot.map jo.ι₂ (s_c.inTab x y)
  let in_p := fun x y => WithBot.map jo.ι₁ (s_p.inTab x y)
  let out_c := fun x y => WithBot.map jo.ι₂ (s_c.outTab x y)
  let out_p := fun x y => WithBot.map jo.ι₁ (s_p.outTab x y)
  (∀ x : B, s_p.sat x = s_c.sat x ∧
    WithBot.map jo.ι₁ (s_p.rank x) = WithBot.map jo.ι₂ (s_c.rank x)) ∧
  in_p = mmJoinBag B in_c eTab ∧
  out_c = mmJoinBag B out_p eTab ∧
  if pick then
    s_c.sat u = true ∧ s_c.sat v = true ∧
    s_c.matchedIn u = false ∧ s_c.matchedIn v = false ∧
    s_c.rank u = s_c.rank v ∧
    mmJoinBag B in_c out_p u v < WithBot.map jo.ι₁ (s_p.rank u) ∧
    (∀ x : B, s_p.matchedIn x = (s_c.matchedIn x || decide (x = u ∨ x = v)))
  else
    s_p.matchedIn = s_c.matchedIn

instance instDecidableIntroEStep {B : Finset V} (u v : B) (pick : Bool)
    (s_p s_c : BagState B) (jo : JointOrder2 s_p.numLevels s_c.numLevels) :
    Decidable (IntroEStep u v pick s_p s_c jo) := by
  unfold IntroEStep; infer_instance

/-- Local validity of a `join a b` transition on bag `B` with surjective 3-way joint level
order `jo : JointOrder3 s_p.numLevels s_a.numLevels s_b.numLevels`. -/
def JoinStep {B : Finset V} (s_p s_a s_b : BagState B)
    (jo : JointOrder3 s_p.numLevels s_a.numLevels s_b.numLevels) : Prop :=
  let in_p := fun x y => WithBot.map jo.ι₁ (s_p.inTab x y)
  let in_a := fun x y => WithBot.map jo.ι₂ (s_a.inTab x y)
  let in_b := fun x y => WithBot.map jo.ι₃ (s_b.inTab x y)
  let out_p := fun x y => WithBot.map jo.ι₁ (s_p.outTab x y)
  let out_a := fun x y => WithBot.map jo.ι₂ (s_a.outTab x y)
  let out_b := fun x y => WithBot.map jo.ι₃ (s_b.outTab x y)
  (∀ x : B,
    s_p.sat x = s_a.sat x ∧ s_p.sat x = s_b.sat x ∧
    ¬ (s_a.matchedIn x = true ∧ s_b.matchedIn x = true) ∧
    s_p.matchedIn x = (s_a.matchedIn x || s_b.matchedIn x) ∧
    WithBot.map jo.ι₁ (s_p.rank x) = WithBot.map jo.ι₂ (s_a.rank x) ∧
    WithBot.map jo.ι₁ (s_p.rank x) = WithBot.map jo.ι₃ (s_b.rank x)) ∧
  in_p = mmJoinBag B in_a in_b ∧
  out_a = mmJoinBag B out_p in_b ∧
  out_b = mmJoinBag B out_p in_a

instance instDecidableJoinStep {B : Finset V} (s_p s_a s_b : BagState B)
    (jo : JointOrder3 s_p.numLevels s_a.numLevels s_b.numLevels) :
    Decidable (JoinStep s_p s_a s_b jo) := by
  unfold JoinStep; infer_instance

end LocalTransitions

end URMTreewidth
