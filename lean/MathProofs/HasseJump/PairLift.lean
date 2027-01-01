import MathProofs.HasseJump.Basic
import MathProofs.HasseTreedepth.Treedepth
import Mathlib.Data.Fintype.Prod

/-!
# The two-level lift with private pairs

The lift of a relation `P` on `V` doubles every vertex into a lower and an upper copy (`Node V`
is `V × Bool`). The order `LiftRel P` of the lift puts a lower copy below an upper copy when the
two are copies of one vertex (the private pair) or when `P` relates the two vertices. It is a
strict order of height two for every `P`: no two of its steps compose.

A dense position map on the lift is *packed* when every private pair is consecutive. At most
`|V|` positions can start a step of the lift (`bumpBound`), the maximum is attained exactly by
the packed orders (`packedOfMax`, `maxOfPacked`), and the packed orders of the lift are, by
reading the positions of the lower copies, exactly the dense position maps that respect `P`
(`packedOrderIff`). `orderEquiv` is the exact bijection between the two. This is the note's
`JumpPairLift.lean`, with the rank of a vertex taken to be its number of predecessors in a
strict order that contains `P`, so that no order instance on `V` is needed.
-/

namespace HasseJump

open Finset

section Lift

variable {V : Type*}

/-- The nodes of the lift: a lower and an upper copy of every vertex. -/
abbrev Node (V : Type*) := V × Bool

/-- `b` is the position right after `a`. -/
def Adjacent (pos : Node V → ℕ) (a b : Node V) : Prop := pos a + 1 = pos b

/-- The order of the lift: a lower copy is below an upper copy when they are private, or when
`P` relates the lower copy's vertex to the upper copy's. -/
def LiftRel (P : V → V → Prop) (a b : Node V) : Prop :=
  a.2 = false ∧ b.2 = true ∧ (a.1 = b.1 ∨ P a.1 b.1)

instance [DecidableEq V] [DecidableRel P] : DecidableRel (LiftRel (V := V) P) :=
  fun a b => inferInstanceAs (Decidable (a.2 = false ∧ b.2 = true ∧ (a.1 = b.1 ∨ P a.1 b.1)))

/-- Every private pair is consecutive. -/
def Packed (pos : Node V → ℕ) : Prop := ∀ v, Adjacent pos (v, false) (v, true)

/-- The steps of the lift that a position map realizes as consecutive pairs. -/
theorem bumpSet_lift [Fintype V] [DecidableEq V] (P : V → V → Prop) [DecidableRel P]
    (pos : Node V → ℕ) :
    bumpSet (LiftRel P) pos =
      univ.filter (fun a => ∃ b, pos a + 1 = pos b ∧ LiftRel P a b) := rfl

/-- The lifted relation is strict of height at most two regardless of `P`: an upper copy cannot
itself start a step. -/
theorem liftHeightTwo (P : V → V → Prop) {a b c : Node V} : ¬ (LiftRel P a b ∧ LiftRel P b c) := by
  rintro ⟨h₁, h₂⟩
  have hc := h₁.2.1.symm.trans h₂.1
  simp at hc

/-- The lifted relation is irreflexive for every `P`. -/
theorem liftIrrefl (P : V → V → Prop) (a : Node V) : ¬ LiftRel P a a := by
  rintro ⟨h₁, h₂, _⟩
  rw [h₂] at h₁
  exact Bool.noConfusion h₁

instance (P : V → V → Prop) : Std.Irrefl (LiftRel (V := V) P) := ⟨liftIrrefl P⟩

/-- The lifted relation is a strict order for every `P`. -/
instance liftIsStrictOrder (P : V → V → Prop) : IsStrictOrder (Node V) (LiftRel P) where
  irrefl := liftIrrefl P
  trans := fun _ _ _ h₁ h₂ => absurd ⟨h₁, h₂⟩ (liftHeightTwo P)

/-- In a height-two order every comparability is a cover, so the covers of the lift are its
steps. -/
theorem covers_lift (P : V → V → Prop) {x y : Node V} :
    HasseTreedepth.Covers (LiftRel P) x y ↔ LiftRel P x y := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun z hz hzy => ?_⟩⟩
  exact absurd ⟨hz, hzy⟩ (liftHeightTwo P)

/-- A position starts at most one step: two steps with the same end have the same start. -/
theorem leftUnique (pos : Node V → ℕ) (hinj : Function.Injective pos) {a b c : Node V}
    (ha : Adjacent pos a c) (hb : Adjacent pos b c) : a = b := by
  apply hinj
  unfold Adjacent at *
  omega

section Finite

variable [Fintype V]

/-- A permutation of the vertices cannot raise every rank. -/
theorem permutationIdentity (rank : V → ℕ) (σ : V ≃ V) (h : ∀ v, rank v ≤ rank (σ v)) :
    ∀ v, rank v = rank (σ v) := by
  have hs : (∑ v, rank (σ v)) = ∑ v, rank v := σ.sum_comp rank
  intro v
  by_contra hn
  have hlt : rank v < rank (σ v) := lt_of_le_of_ne (h v) hn
  have hsum : (∑ v, rank v) < ∑ v, rank (σ v) := by
    apply Finset.sum_lt_sum
    · intro i _
      exact h i
    · exact ⟨v, Finset.mem_univ _, hlt⟩
  omega

/-- The lower copies: the only positions that can start a step of the lift. -/
def lowerSources : Finset (Node V) := Finset.univ.product ({false} : Finset Bool)

theorem lowerSourcesCard : (lowerSources (V := V)).card = Fintype.card V := by
  simp [lowerSources]

theorem bumpsSubset (P : V → V → Prop) [DecidableEq V] [DecidableRel P] (pos : Node V → ℕ) :
    bumpSet (LiftRel P) pos ⊆ lowerSources := by
  classical
  intro a ha
  obtain ⟨b, _, hl⟩ := (Finset.mem_filter.mp ha).2
  rcases a with ⟨v, j⟩
  have hj : j = false := hl.1
  subst j
  simp [lowerSources]

/-- **At most `|V|` bumps.** Each lower copy starts at most one step of the lift. -/
theorem bumpBound (P : V → V → Prop) [DecidableEq V] [DecidableRel P] (pos : Node V → ℕ) :
    (bumpSet (LiftRel P) pos).card ≤ Fintype.card V := by
  rw [← lowerSourcesCard]
  exact Finset.card_le_card (bumpsSubset P pos)

/-- **Maximum bumps force the private pairing.** A strict ranking along `P` eliminates every
other matching of the lower copies. -/
theorem packedOfMax (P : V → V → Prop) [DecidableEq V] [DecidableRel P] (pos : Node V → ℕ)
    (hinj : Function.Injective pos) (rank : V → ℕ)
    (hRank : ∀ {a b}, P a b → rank a < rank b)
    (he : (bumpSet (LiftRel P) pos).card = Fintype.card V) : Packed pos := by
  classical
  have heq : bumpSet (LiftRel P) pos = lowerSources :=
    Finset.eq_of_subset_of_card_le (bumpsSubset P pos) (by rw [lowerSourcesCard, he])
  have existsTarget (x : V) :
      ∃ y, Adjacent pos (x, false) (y, true) ∧ (x = y ∨ P x y) := by
    have hmem : (x, false) ∈ bumpSet (LiftRel P) pos := by rw [heq]; simp [lowerSources]
    obtain ⟨b, ha, hb⟩ := (Finset.mem_filter.mp hmem).2
    rcases b with ⟨y, j⟩
    obtain ⟨_, hj, hr⟩ := hb
    change j = true at hj
    subst j
    exact ⟨y, ha, hr⟩
  choose f hf using existsTarget
  have inject : Function.Injective f := by
    intro x y he
    have hx := (hf x).1
    have hy := (hf y).1
    rw [← he] at hy
    exact congrArg Prod.fst (leftUnique pos hinj hx hy)
  let σ : V ≃ V := Equiv.ofBijective f ⟨inject, Finite.surjective_of_injective inject⟩
  have hle : ∀ v, rank v ≤ rank (σ v) := by
    intro v
    change rank v ≤ rank (f v)
    rcases (hf v).2 with h | h
    · rw [← h]
    · exact (hRank h).le
  intro v
  have hr : rank v = rank (f v) := permutationIdentity rank σ hle v
  have hv : v = f v := by
    rcases (hf v).2 with h | h
    · exact h
    · exact False.elim ((ne_of_lt (hRank h)) hr)
  have ha := (hf v).1
  rwa [← hv] at ha

theorem maxOfPacked (P : V → V → Prop) [DecidableEq V] [DecidableRel P] (pos : Node V → ℕ)
    (h : Packed pos) : (bumpSet (LiftRel P) pos).card = Fintype.card V := by
  classical
  have heq : bumpSet (LiftRel P) pos = lowerSources := by
    apply Finset.Subset.antisymm (bumpsSubset P pos)
    intro a ha
    rcases a with ⟨v, j⟩
    have hj : j = false := by simpa [lowerSources] using ha
    subst j
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, ⟨(v, true), h v, rfl, rfl, Or.inl rfl⟩⟩
  rw [heq, lowerSourcesCard]

open Classical in
/-- The number of elements strictly below a vertex. -/
noncomputable def predRank (lt : V → V → Prop) (a : V) : ℕ := (univ.filter fun x => lt x a).card

theorem predRank_strict [Std.Irrefl lt] [IsTrans V lt] {a b : V} (h : lt a b) :
    predRank lt a < predRank lt b := by
  classical
  unfold predRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro x hx
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, trans_of lt (Finset.mem_filter.mp hx).2 h⟩
  · intro he
    have hh : a ∈ univ.filter fun x => lt x b := by simp [h]
    rw [← he] at hh
    exact absurd (Finset.mem_filter.mp hh).2 (irrefl_of lt a)

/-- Maximum bumps force the private pairing, with the rank taken in a strict order above `P`. -/
theorem packedOfMaxOrder [DecidableEq V] (P lt : V → V → Prop) [DecidableRel P] [Std.Irrefl lt]
    [IsTrans V lt]
    (hP : ∀ {a b}, P a b → lt a b) (pos : Node V → ℕ) (hinj : Function.Injective pos)
    (he : (bumpSet (LiftRel P) pos).card = Fintype.card V) : Packed pos :=
  packedOfMax P pos hinj (predRank lt) (fun h => predRank_strict (hP h)) he

end Finite

/-- Reading the starts of the consecutive private pairs recovers `P`. -/
theorem packedOrderIff (P : V → V → Prop) (irr : ∀ x, ¬ P x x) (pos : Node V → ℕ)
    (hinj : Function.Injective pos) (hp : Packed pos) :
    (∀ a b, LiftRel P a b → pos a < pos b) ↔ (∀ x y, P x y → pos (x, false) < pos (y, false)) := by
  constructor
  · intro h x y rel
    have hne : x ≠ y := by intro he; subst y; exact irr x rel
    have hn : pos (x, false) ≠ pos (y, false) := fun he => hne (congrArg Prod.fst (hinj he))
    have h₁ := h (x, false) (y, true) ⟨rfl, rfl, Or.inr rel⟩
    have h₂ := hp y
    unfold Adjacent at h₂
    omega
  · intro h a b hab
    rcases a with ⟨u, i⟩
    rcases b with ⟨v, j⟩
    rcases hab with ⟨hi, hj, rel⟩
    change i = false at hi
    change j = true at hj
    subst i
    subst j
    have h₂ := hp v
    unfold Adjacent at h₂
    rcases rel with hh | hh
    · change u = v at hh
      subst u
      omega
    · have h₁ := h u v hh
      omega

/-- Doubling the positions: the lower copy takes the even slot, the upper copy the odd one. -/
def expandPair (f : V → ℕ) (v : Node V) : ℕ := 2 * f v.1 + (if v.2 then 1 else 0)

theorem expandPairInjective (f : V → ℕ) (hinj : Function.Injective f) :
    Function.Injective (expandPair f) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  cases i <;> cases j <;> simp only [expandPair, Bool.false_eq_true, ite_false, ite_true] at h
  · have h' := hinj (by omega : f a = f b)
    subst b
    rfl
  · omega
  · omega
  · have h' := hinj (by omega : f a = f b)
    subst b
    rfl

theorem expandPairPacked (f : V → ℕ) : Packed (expandPair f) := by
  intro v
  simp [expandPair, Adjacent]

/-- In a dense packed ordering, every even slot opens a private pair. -/
theorem everyEvenStart (n : ℕ) (pos : Node V → ℕ) (hinj : Function.Injective pos)
    (pack : Packed pos) (full : ∀ k < 2 * n, ∃ a, pos a = k) : ∀ j < n, ∃ v, pos (v, false) = 2 * j := by
  intro j
  induction j with
  | zero =>
    intro hj
    obtain ⟨⟨v, b⟩, he⟩ := full 0 (by omega)
    cases b
    · exact ⟨v, by omega⟩
    · have h := pack v
      unfold Adjacent at h
      omega
  | succ j ih =>
    intro hj
    obtain ⟨⟨v, b⟩, he⟩ := full (2 * (j + 1)) (by omega)
    cases b
    · exact ⟨v, he⟩
    · obtain ⟨u, hu⟩ := ih (by omega)
      have h₁ := pack u
      have h₂ := pack v
      unfold Adjacent at h₁ h₂
      have hex : pos (u, true) = pos (v, false) := by omega
      have hbad := congrArg Prod.snd (hinj hex)
      simp at hbad

/-- A dense packed ordering is the doubling of the positions of its lower copies. -/
theorem densePackedReconstruct (n : ℕ) (pos : Node V → ℕ) (hinj : Function.Injective pos)
    (pack : Packed pos) (full : ∀ k < 2 * n, ∃ a, pos a = k) (bounded : ∀ a, pos a < 2 * n) :
    expandPair (fun v => pos (v, false) / 2) = pos := by
  have oddNever (v : V) : pos (v, false) = 2 * (pos (v, false) / 2) := by
    let j := pos (v, false) / 2
    have hj : j < n := by
      dsimp [j]
      have hb := bounded (v, false)
      omega
    obtain ⟨u, hu⟩ := everyEvenStart n pos hinj pack full j hj
    have hup := pack u
    unfold Adjacent at hup
    by_contra he
    have eq : pos (v, false) = pos (u, true) := by dsimp [j] at hu; omega
    have hbad := congrArg Prod.snd (hinj eq)
    simp at hbad
  funext a
  rcases a with ⟨v, b⟩
  cases b
  · simpa [expandPair] using (oddNever v).symm
  · have hh := pack v
    have hpar := oddNever v
    unfold Adjacent at hh
    simp [expandPair]
    omega

theorem expandDense (n : ℕ) (f : V → ℕ) (h : Dense n f) : Dense (2 * n) (expandPair f) := by
  refine ⟨expandPairInjective f h.1, ?_, ?_⟩
  · intro k hk
    obtain ⟨v, hv⟩ := h.2.1 (k / 2) (by omega)
    by_cases he : k % 2 = 0
    · refine ⟨(v, false), ?_⟩
      simp [expandPair, hv]
      omega
    · refine ⟨(v, true), ?_⟩
      simp [expandPair, hv]
      omega
  · rintro ⟨v, b⟩
    have hh := h.2.2 v
    cases b <;> simp [expandPair] <;> omega

theorem collapseDense (n : ℕ) (pos : Node V → ℕ) (h : Dense (2 * n) pos) (pack : Packed pos) :
    Dense n (fun v => pos (v, false) / 2) := by
  have re := densePackedReconstruct n pos h.1 pack h.2.1 h.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro a b he
    change pos (a, false) / 2 = pos (b, false) / 2 at he
    have ha := congrFun re (a, false)
    have hb := congrFun re (b, false)
    simp only [expandPair, Bool.false_eq_true, ite_false, Nat.add_zero] at ha hb
    exact congrArg Prod.fst (h.1 (by omega : pos (a, false) = pos (b, false)))
  · intro j hj
    obtain ⟨v, hv⟩ := everyEvenStart n pos h.1 pack h.2.1 j hj
    refine ⟨v, ?_⟩
    change pos (v, false) / 2 = j
    omega
  · intro v
    change pos (v, false) / 2 < n
    have hh := h.2.2 (v, false)
    omega

section

variable [DecidableEq V]

/-- **The exact bijection.** Dense position maps respecting `P` and dense maximum-bump orders
of the lift: the lift of a position map is packed and attains the maximum, and a dense order
attaining the maximum is packed, so its lower copies give back a position map respecting `P`. -/
noncomputable def orderEquiv [Fintype V] (P : V → V → Prop) [DecidableRel P] (irr : ∀ x, ¬ P x x)
    (rank : V → ℕ) (hRank : ∀ {a b}, P a b → rank a < rank b) (n : ℕ) :
    {f : V → ℕ // Dense n f ∧ (∀ a b, P a b → f a < f b)} ≃
    {pos : Node V → ℕ // Dense (2 * n) pos ∧ (∀ a b, LiftRel P a b → pos a < pos b) ∧
      (bumpSet (LiftRel P) pos).card = Fintype.card V} where
  toFun f :=
    ⟨expandPair f.1, expandDense n f.1 f.2.1,
      (packedOrderIff P irr _ (expandPairInjective _ f.2.1.1) (expandPairPacked _)).mpr (by
        intro a b h
        have hh := f.2.2 a b h
        simp [expandPair]
        omega),
      maxOfPacked _ _ (expandPairPacked _)⟩
  invFun pos := by
    have pack := packedOfMax P pos.1 pos.2.1.1 rank hRank pos.2.2.2
    refine ⟨fun v => pos.1 (v, false) / 2, collapseDense n pos.1 pos.2.1 pack, ?_⟩
    intro a b h
    have hr := (packedOrderIff P irr pos.1 pos.2.1.1 pack).mp pos.2.2.1 a b h
    have re := densePackedReconstruct n pos.1 pos.2.1.1 pack pos.2.1.2.1 pos.2.1.2.2
    have ha := congrFun re (a, false)
    have hb := congrFun re (b, false)
    simp only [expandPair, Bool.false_eq_true, ite_false, Nat.add_zero] at ha hb
    change pos.1 (a, false) / 2 < pos.1 (b, false) / 2
    omega
  left_inv f := by
    apply Subtype.ext
    funext v
    change (expandPair f.1 (v, false)) / 2 = f.1 v
    simp [expandPair]
  right_inv pos := by
    apply Subtype.ext
    exact densePackedReconstruct n pos.1 pos.2.1.1 (packedOfMax P pos.1 pos.2.1.1 rank hRank
      pos.2.2.2) pos.2.1.2.1 pos.2.1.2.2

end

end Lift

end HasseJump
