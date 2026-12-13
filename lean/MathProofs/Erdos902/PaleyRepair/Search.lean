import MathProofs.Erdos902.PaleyRepair.Model
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# The residual search

Fix a tournament `U` on `V` with property `S_4` and at most 20 arcs of `T` reversed
(`R = reversedArcs T U`). A search state records a set `F ⊆ R` of arcs known to be reversed,
as a bitmask (bit `u * 66 + v` marks the arc `u → v`), together with a lower bound `sz` on
`|F|` (`Inv`). Two kinds of steps close the search:

* **Cut** on a 3-set `X` (`cut_sound`). By the five-dominator lemma (`five_dominators`),
  `X` has at least 5 common `U`-dominators. A dominator `v` is not *blocked* (no arc `v → u`,
  `u ∈ X`, lies in `F`), and it forces the reversal of its *price*, the arcs `u → v` of `T`
  with `u ∈ X` outside `F`. These arcs are new and distinct for distinct `v`, so
  `|F| + (the 5 smallest prices) ≤ 20`. The cut succeeds when this fails.
* **Branch** on a 4-set `Q` (`branch_option`). Its `U`-dominator `v` is one of the options
  enumerated by the checker, and adding `v`'s price to `F` preserves the invariant.

A certificate (`Cert`) is a root cut, or a root branch whose children are all closed by
cuts. `checkCert_sound`: a certificate that checks from a state satisfying `Inv U` is a
contradiction.
-/

namespace PaleyRepair

open List

/-! ## The checker -/

/-- A search state: the mask `fm` of arcs of `T` known to be reversed (bit `u * 66 + v` for the
arc `u → v`) and a lower bound `sz` on their number. -/
structure State where
  fm : ℕ
  sz : ℕ

/-- The bit marking the arc `u → v`. It is irreducible so that elaboration never unfolds the
multiplication; the kernel still evaluates it. -/
@[irreducible] def arcBit (u v : ℕ) : ℕ := u * 66 + v

theorem arcBit_inj {a b c d : ℕ} (hb : b < 66) (hd : d < 66) (h : arcBit a b = arcBit c d) :
    a = c ∧ b = d := by
  unfold arcBit at h
  omega

/-- `v` is blocked for `X`: a reversed arc `v → u` with `u ∈ X` is marked, so `v` cannot
dominate `X`. -/
def blocked (fm : ℕ) (X : List ℕ) (v : ℕ) : Bool := X.any fun u => fm.testBit (arcBit v u)

/-- The price of `v` for `X`: the `u ∈ X` whose arc `u → v` of `T` is not yet marked. -/
def needs (fm : ℕ) (X : List ℕ) (v : ℕ) : List ℕ :=
  X.filter fun u => (inT v).testBit u && !fm.testBit (arcBit u v)

/-- Mark the arcs `u → v`, `u ∈ l`. -/
def addArcs (fm : ℕ) (l : List ℕ) (v : ℕ) : ℕ := l.foldl (fun m u => m ||| 2 ^ arcBit u v) fm

/-- A candidate dominator of `X`: outside `X` and not blocked. -/
def cand (st : State) (X : List ℕ) (v : ℕ) : Bool := !decide (v ∈ X) && !blocked st.fm X v

/-- The number of candidates for `X`. -/
def ncand (st : State) (X : List ℕ) : ℕ := ((List.range 66).filter (cand st X)).length

/-- The number of candidates for `X` of price at most `k`. -/
def cnt (st : State) (X : List ℕ) (k : ℕ) : ℕ :=
  ((List.range 66).filter fun v => cand st X v && decide ((needs st.fm X v).length ≤ k)).length

/-- `X` lists `k` distinct vertices. -/
def validSet (k : ℕ) (X : List ℕ) : Bool :=
  (X.length == k) && decide X.Nodup && X.all fun u => decide (u < 66)

/-- The cut test for the 3-set `X`: fewer than 5 candidates, or the 5 cheapest candidates
cost more than the budget left. -/
def cutOK (st : State) (X : List ℕ) : Bool :=
  validSet 3 X && (decide (ncand st X < 5) ||
    decide (20 < st.sz + (5 - cnt st X 0) + (5 - cnt st X 1) + (5 - cnt st X 2)))

/-- `v` is an option when branching on `Q`: a candidate whose price fits in the budget. -/
def isOpt (st : State) (Q : List ℕ) (v : ℕ) : Bool :=
  cand st Q v && decide (st.sz + (needs st.fm Q v).length ≤ 20)

/-- The state after `v` is chosen as the dominator of `Q`. -/
def child (st : State) (Q : List ℕ) (v : ℕ) : State :=
  ⟨addArcs st.fm (needs st.fm Q v) v, st.sz + (needs st.fm Q v).length⟩

/-- `f` holds along two lists of equal length. -/
def all2 {α β : Type*} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && all2 f as bs
  | _, _ => false

/-- A certificate: a cut, or a branch on a 4-set with one cut triple per option, in order. -/
inductive Cert where
  | cut (X : List ℕ)
  | branch (Q : List ℕ) (kids : List (List ℕ))

/-- Check a certificate from a state. -/
def checkCert (st : State) : Cert → Bool
  | .cut X => cutOK st X
  | .branch Q kids =>
    validSet 4 Q && all2 cutOK (((List.range 66).filter (isOpt st Q)).map (child st Q)) kids

/-- The seed state marking the arcs `x → c`, `x ∈ G`. -/
def seedState (c : ℕ) (G : List ℕ) : State := ⟨addArcs 0 G c, G.length⟩

/-! ## Semantics -/

/-- The pairs on which a Boolean relation holds. Its membership lemma is proved for a general
`Fintype`, so that it never makes the elaborator evaluate `Finset.univ` on `V × V`. -/
def pairsWith {α : Type*} [Fintype α] (P : α → α → Bool) : Finset (α × α) :=
  Finset.univ.filter fun p => P p.1 p.2 = true

theorem mem_pairsWith {α : Type*} [Fintype α] {P : α → α → Bool} {p : α × α} :
    p ∈ pairsWith P ↔ P p.1 p.2 = true := by
  unfold pairsWith
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ p))

/-- The arcs marked in `fm` (irreducible, like `reversedArcs`; use `mem_arcsOf`). -/
@[irreducible] def arcsOf (fm : ℕ) : Finset (V × V) :=
  pairsWith fun a b => fm.testBit (arcBit a.val b.val)

/-- The invariant: the marked arcs are reversed in `U`, and `sz` bounds their number. -/
def Inv (U : V → V → Prop) (st : State) : Prop :=
  arcsOf st.fm ⊆ reversedArcs T U ∧ st.sz ≤ (arcsOf st.fm).card

theorem mem_arcsOf {fm : ℕ} {a b : V} :
    (a, b) ∈ arcsOf fm ↔ fm.testBit (arcBit a.val b.val) = true := by
  unfold arcsOf
  exact mem_pairsWith

theorem testBit_addArcs (fm : ℕ) (l : List ℕ) (v i : ℕ) :
    (addArcs fm l v).testBit i = (fm.testBit i || l.any fun u => decide (arcBit u v = i)) := by
  induction l generalizing fm with
  | nil => simp [addArcs]
  | cons u l ih =>
    simp only [addArcs, List.foldl_cons] at ih ⊢
    rw [ih, Nat.testBit_or, Nat.testBit_two_pow, List.any_cons, Bool.or_assoc]

theorem length_filter_range (P : ℕ → Bool) :
    ((List.range 66).filter P).length = (Finset.univ.filter fun z : V => P z.val = true).card := by
  have h : (Finset.univ.filter fun z : V => P z.val = true).map Fin.valEmbedding =
      ((List.range 66).filter P).toFinset := by
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, List.mem_toFinset, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.isLt, hz⟩
    · rintro ⟨hi, hP⟩
      exact ⟨⟨i, hi⟩, hP, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, h,
    List.toFinset_card_of_nodup (List.nodup_range.filter _)]

theorem validSet_spec {k : ℕ} {X : List ℕ} (h : validSet k X = true) :
    X.length = k ∧ X.Nodup ∧ ∀ u ∈ X, u < 66 := by
  simp only [validSet, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The arcs `u → z`, `u ∈ l`, as a set of arcs. -/
def arcsInto (l : List ℕ) (z : V) : Finset (V × V) := (toFS l).image fun u => (u, z)

theorem mem_arcsInto {l : List ℕ} {z : V} {p : V × V} :
    p ∈ arcsInto l z ↔ p.1.val ∈ l ∧ p.2 = z := by
  unfold arcsInto
  rw [Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨mem_toFS.1 hu, rfl⟩
  · rintro ⟨hu, hz⟩
    exact ⟨p.1, mem_toFS.2 hu, by rw [← hz]⟩

theorem card_arcsInto {l : List ℕ} (hnd : l.Nodup) (hlt : ∀ u ∈ l, u < 66) (z : V) :
    (arcsInto l z).card = l.length := by
  unfold arcsInto
  rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), card_toFS hnd hlt]

theorem arcsOf_addArcs (fm : ℕ) (l : List ℕ) (z : V) :
    arcsOf (addArcs fm l z.val) = arcsOf fm ∪ arcsInto l z := by
  ext ⟨a, b⟩
  rw [Finset.mem_union, mem_arcsOf, mem_arcsOf, mem_arcsInto, testBit_addArcs,
    Bool.or_eq_true, List.any_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · rintro (h | ⟨u, hu, he⟩)
    · exact Or.inl h
    · obtain ⟨rfl, hzb⟩ := arcBit_inj z.isLt b.isLt he
      exact Or.inr ⟨hu, Fin.ext hzb.symm⟩
  · rintro (h | ⟨hu, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a.val, hu, rfl⟩

/-- Marking new reversed arcs into `z` preserves the invariant. -/
theorem inv_addArcs {U : V → V → Prop} {st : State} (hinv : Inv U st) {l : List ℕ}
    (hnd : l.Nodup) (hlt : ∀ u ∈ l, u < 66) {z : V}
    (hl : ∀ u (hu : u ∈ l), T ⟨u, hlt u hu⟩ z ∧ U z ⟨u, hlt u hu⟩ ∧
      st.fm.testBit (arcBit u z.val) = false) :
    Inv U ⟨addArcs st.fm l z.val, st.sz + l.length⟩ := by
  have hdisj : Disjoint (arcsOf st.fm) (arcsInto l z) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hF hN
    obtain ⟨ha, rfl⟩ := mem_arcsInto.1 hN
    rw [mem_arcsOf] at hF
    rw [(hl a.val ha).2.2] at hF
    exact Bool.false_ne_true hF
  refine ⟨?_, ?_⟩
  · show arcsOf (addArcs st.fm l z.val) ⊆ _
    rw [arcsOf_addArcs]
    refine Finset.union_subset hinv.1 ?_
    rintro ⟨a, b⟩ hN
    obtain ⟨ha, rfl⟩ := mem_arcsInto.1 hN
    have h := hl a.val ha
    rw [mem_reversedArcs]
    exact ⟨h.1, h.2.1⟩
  · show st.sz + l.length ≤ (arcsOf (addArcs st.fm l z.val)).card
    rw [arcsOf_addArcs, Finset.card_union_of_disjoint hdisj, card_arcsInto hnd hlt]
    exact Nat.add_le_add_right hinv.2 _

/-! ## Dominators -/

open Classical in
/-- The common `U`-dominators of `X` (irreducible; use `mem_domSet`). -/
@[irreducible] noncomputable def domSet (U : V → V → Prop) (X : Finset V) : Finset V :=
  Finset.univ.filter fun z => ∀ x ∈ X, U z x

theorem mem_domSet {U : V → V → Prop} {X : Finset V} {z : V} :
    z ∈ domSet U X ↔ ∀ x ∈ X, U z x := by
  classical
  unfold domSet
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ z))

/-- **Five-dominator lemma.** In a tournament on `V` with property `S_4`, every 3-set has at
least 5 common dominators. -/
theorem five_dominators {U : V → V → Prop} (hU : IsTournament U) (hS : HasSchutte 4 U)
    {X : Finset V} (hX : X.card = 3) : 5 ≤ (domSet U X).card := by
  set D := domSet U X with hD
  have hmemD : ∀ {d}, d ∈ D ↔ ∀ x ∈ X, U d x := mem_domSet
  -- every vertex outside `X` is beaten by a common dominator of `X`
  have hout : ∀ z ∉ X, ∃ d ∈ D, U d z := by
    intro z hz
    obtain ⟨d, hd⟩ := hS (insert z X) (by rw [Finset.card_insert_of_notMem hz, hX])
    exact ⟨d, hmemD.2 fun x hx => hd x (Finset.mem_insert_of_mem hx),
      hd z (Finset.mem_insert_self _ _)⟩
  have hdisj : Disjoint D X := by
    rw [Finset.disjoint_left]
    intro d hd hdX
    exact hU.irrefl d (hmemD.1 hd d hdX)
  have hne : D.Nonempty := by
    obtain ⟨z, hz⟩ : ∃ z, z ∉ X := by
      by_contra h
      push Not at h
      have := Finset.card_le_card (fun z _ => h z : (Finset.univ : Finset V) ⊆ X)
      rw [Finset.card_univ, Fintype.card_fin, hX] at this
      omega
    obtain ⟨d, hd, -⟩ := hout z hz
    exact ⟨d, hd⟩
  by_contra hlt
  push Not at hlt
  have hDX : (D ∪ X).card = D.card + 3 := by rw [Finset.card_union_of_disjoint hdisj, hX]
  have hpos := hne.card_pos
  obtain ⟨Y, hDY, -, hY⟩ :=
    Finset.exists_subsuperset_card_eq Finset.subset_union_left (by omega : D.card ≤ 4)
      (by omega : 4 ≤ (D ∪ X).card)
  obtain ⟨z, hz⟩ := hS Y hY
  obtain ⟨d, hd⟩ := hne
  by_cases hzX : z ∈ X
  · exact hU.asymm z d (hz d (hDY hd)) (hmemD.1 hd z hzX)
  · obtain ⟨d', hd', hd'z⟩ := hout z hzX
    exact hU.asymm z d' (hz d' (hDY hd')) hd'z

/-- A common dominator of `X` is a candidate, and its price consists of reversed arcs. -/
theorem dominator_facts {U : V → V → Prop} (hU : IsTournament U) {st : State}
    (hinv : Inv U st) {X : List ℕ} (hlt : ∀ u ∈ X, u < 66) {z : V}
    (hz : ∀ x ∈ toFS X, U z x) :
    cand st X z.val = true ∧
      ∀ u (hu : u ∈ needs st.fm X z.val), u ∈ X ∧ T ⟨u, hlt u (List.mem_filter.1 hu).1⟩ z ∧
        U z ⟨u, hlt u (List.mem_filter.1 hu).1⟩ ∧ st.fm.testBit (arcBit u z.val) = false := by
  refine ⟨?_, fun u hu => ?_⟩
  · simp only [cand, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨fun hzX => hU.irrefl z (hz z (mem_toFS.2 hzX)), ?_⟩
    rw [blocked, Bool.eq_false_iff]
    intro hb
    obtain ⟨u, hu, hbit⟩ := List.any_eq_true.1 hb
    have hmem : (z, (⟨u, hlt u hu⟩ : V)) ∈ arcsOf st.fm := by
      rw [mem_arcsOf]
      exact hbit
    have hrev := mem_reversedArcs.1 (hinv.1 hmem)
    exact hU.asymm _ _ (hz ⟨u, hlt u hu⟩ (mem_toFS.2 hu)) hrev.2
  · have hu' := List.mem_filter.1 hu
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu'
    exact ⟨hu'.1, hu'.2.1, hz _ (mem_toFS.2 hu'.1), hu'.2.2⟩

theorem needs_nodup {fm : ℕ} {X : List ℕ} (hnd : X.Nodup) (v : ℕ) : (needs fm X v).Nodup :=
  hnd.filter _

theorem needs_lt {fm : ℕ} {X : List ℕ} (hlt : ∀ u ∈ X, u < 66) (v : ℕ) :
    ∀ u ∈ needs fm X v, u < 66 :=
  fun u hu => hlt u (List.mem_filter.1 hu).1

/-- The state after a dominator `z` of `X` is chosen satisfies the invariant. -/
theorem inv_child {U : V → V → Prop} (hU : IsTournament U) {st : State} (hinv : Inv U st)
    {X : List ℕ} (hnd : X.Nodup) (hlt : ∀ u ∈ X, u < 66) {z : V}
    (hz : ∀ x ∈ toFS X, U z x) : Inv U (child st X z.val) := by
  have hf := (dominator_facts hU hinv hlt hz).2
  exact inv_addArcs hinv (needs_nodup hnd _) (needs_lt hlt _) fun u hu =>
    ⟨(hf u hu).2.1, (hf u hu).2.2.1, (hf u hu).2.2.2⟩

/-! ## Soundness of cuts and branches -/

/-- **Cut soundness.** -/
theorem cut_sound {U : V → V → Prop} (hU : IsTournament U) (hS : HasSchutte 4 U)
    (hR : (reversedArcs T U).card ≤ 20) {st : State} (hinv : Inv U st) {X : List ℕ}
    (h : cutOK st X = true) : False := by
  rw [cutOK, Bool.and_eq_true] at h
  obtain ⟨hlen, hnd, hlt⟩ := validSet_spec h.1
  have hXc : (toFS X).card = 3 := by rw [card_toFS hnd hlt, hlen]
  set D := domSet U (toFS X) with hD
  have hD5 : 5 ≤ D.card := five_dominators hU hS hXc
  have hdom : ∀ z ∈ D, ∀ x ∈ toFS X, U z x := fun z hz => mem_domSet.1 hz
  have hcand : ∀ z ∈ D, cand st X z.val = true :=
    fun z hz => (dominator_facts hU hinv hlt (hdom z hz)).1
  -- the price of `z`
  set nd : V → ℕ := fun z => (needs st.fm X z.val).length with hnd_def
  -- candidates of bounded price
  have hcnt : ∀ k, (D.filter fun z => nd z ≤ k).card ≤ cnt st X k := by
    intro k
    rw [cnt, length_filter_range]
    apply Finset.card_le_card
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hcand z hz.1, hz.2⟩
  have hncand : D.card ≤ ncand st X := by
    rw [ncand, length_filter_range]
    apply Finset.card_le_card
    intro z hz
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hcand z hz⟩
  -- the reversed arcs: the marked ones and the prices of the dominators, all distinct
  have hsub : arcsOf st.fm ∪ D.biUnion (fun z => arcsInto (needs st.fm X z.val) z) ⊆
      reversedArcs T U := by
    refine Finset.union_subset hinv.1 ?_
    intro p hp
    obtain ⟨z, hz, hp⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨hpn, hpz⟩ := mem_arcsInto.1 hp
    obtain ⟨-, hT, hUz, -⟩ := (dominator_facts hU hinv hlt (hdom z hz)).2 _ hpn
    rw [mem_reversedArcs, hpz]
    exact ⟨hT, hUz⟩
  have hdisj : Disjoint (arcsOf st.fm) (D.biUnion fun z => arcsInto (needs st.fm X z.val) z) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hF hp
    obtain ⟨z, hz, hp⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨hpn, hpz⟩ := mem_arcsInto.1 hp
    obtain ⟨-, -, -, hbit⟩ := (dominator_facts hU hinv hlt (hdom z hz)).2 _ hpn
    have hb : b = z := hpz
    rw [mem_arcsOf, hb, hbit] at hF
    exact Bool.false_ne_true hF
  have hpw : (D : Set V).PairwiseDisjoint fun z => arcsInto (needs st.fm X z.val) z := by
    intro z _ z' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hp'
    exact hne ((mem_arcsInto.1 hp).2.symm.trans (mem_arcsInto.1 hp').2)
  have hbig : (arcsOf st.fm).card + ∑ z ∈ D, nd z ≤ 20 := by
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hpw] at this
    have hsum : ∑ z ∈ D, (arcsInto (needs st.fm X z.val) z).card = ∑ z ∈ D, nd z :=
      Finset.sum_congr rfl fun z _ =>
        card_arcsInto (needs_nodup hnd _) (needs_lt hlt _) z
    omega
  -- the 5 cheapest prices
  have hlayer : ∀ k, 5 - cnt st X k ≤ (D.filter fun z => k < nd z).card := by
    intro k
    have h1 := Finset.card_filter_add_card_filter_not (s := D) (fun z => k < nd z)
    have h2 : (D.filter fun z => ¬ k < nd z) = D.filter fun z => nd z ≤ k := by
      congr 1
      ext z
      omega
    have h3 := hcnt k
    rw [h2] at h1
    omega
  have hsum3 : (D.filter fun z => 0 < nd z).card + (D.filter fun z => 1 < nd z).card +
      (D.filter fun z => 2 < nd z).card ≤ ∑ z ∈ D, nd z := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    split_ifs <;> omega
  have l0 := hlayer 0
  have l1 := hlayer 1
  have l2 := hlayer 2
  have hsz := hinv.2
  have h2 := h.2
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h2
  omega

/-- **Branch soundness.** The dominator of a 4-set `Q` is an option, and its child state
satisfies the invariant. -/
theorem branch_option {U : V → V → Prop} (hU : IsTournament U) (hS : HasSchutte 4 U)
    (hR : (reversedArcs T U).card ≤ 20) {st : State} (hinv : Inv U st) {Q : List ℕ}
    (hQ : validSet 4 Q = true) :
    ∃ z : V, isOpt st Q z.val = true ∧ Inv U (child st Q z.val) := by
  obtain ⟨hlen, hnd, hlt⟩ := validSet_spec hQ
  obtain ⟨z, hz⟩ := hS (toFS Q) (by rw [card_toFS hnd hlt, hlen])
  have hc := inv_child hU hinv hnd hlt hz
  refine ⟨z, ?_, hc⟩
  rw [isOpt, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨(dominator_facts hU hinv hlt hz).1, ?_⟩
  exact hc.2.trans ((Finset.card_le_card hc.1).trans hR)

theorem all2_sound {α β : Type*} {f : α → β → Bool} :
    ∀ {as : List α} {bs : List β}, all2 f as bs = true → ∀ a ∈ as, ∃ b ∈ bs, f a b = true
  | [], [], _, a, ha => absurd ha List.not_mem_nil
  | a :: as, b :: bs, h, x, hx => by
    rw [all2, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, List.mem_cons_self .., h.1⟩
    · obtain ⟨b', hb', hf⟩ := all2_sound h.2 x hx
      exact ⟨b', List.mem_cons_of_mem _ hb', hf⟩
  | [], _ :: _, h, _, _ => by simp [all2] at h
  | _ :: _, [], h, _, _ => by simp [all2] at h

/-- **Certificate soundness.** -/
theorem checkCert_sound {U : V → V → Prop} (hU : IsTournament U) (hS : HasSchutte 4 U)
    (hR : (reversedArcs T U).card ≤ 20) {st : State} (hinv : Inv U st) (cert : Cert)
    (h : checkCert st cert = true) : False := by
  cases cert with
  | cut X => exact cut_sound hU hS hR hinv h
  | branch Q kids =>
    rw [checkCert, Bool.and_eq_true] at h
    obtain ⟨z, hopt, hinv'⟩ := branch_option hU hS hR hinv h.1
    have hmem : child st Q z.val ∈ ((List.range 66).filter (isOpt st Q)).map (child st Q) :=
      List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_range.2 z.isLt, hopt⟩)
    obtain ⟨X, -, hX⟩ := all2_sound h.2 _ hmem
    exact cut_sound hU hS hR hinv' hX

/-- The seed state is sound when its arcs are reversed. -/
theorem inv_seedState {U : V → V → Prop} {c : V} {G : List ℕ} (hnd : G.Nodup)
    (hlt : ∀ x ∈ G, x < 66)
    (hG : ∀ x (hx : x ∈ G), T ⟨x, hlt x hx⟩ c ∧ U c ⟨x, hlt x hx⟩) :
    Inv U (seedState c.val G) := by
  have h0 : Inv U ⟨0, 0⟩ := by
    refine ⟨fun ⟨a, b⟩ hp => ?_, Nat.zero_le _⟩
    have hp' : Nat.testBit 0 (arcBit a.val b.val) = true := mem_arcsOf.1 hp
    rw [Nat.zero_testBit] at hp'
    exact absurd hp' Bool.false_ne_true
  have := inv_addArcs h0 hnd hlt (z := c) fun x hx =>
    ⟨(hG x hx).1, (hG x hx).2, Nat.zero_testBit _⟩
  simpa [seedState] using this

end PaleyRepair
