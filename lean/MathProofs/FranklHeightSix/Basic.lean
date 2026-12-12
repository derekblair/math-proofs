import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Preorder.Chain

/-!
# Height-six Frankl counterexamples: definitions

PR #138 studies the empty-set-free, strict-majority form of Frankl's union-closed sets
conjecture for families of bounded inclusion height. A *counterexample of height at most `h`*
is a nonempty finite family `F` of distinct nonempty finite sets that is union-closed, has no
chain of more than `h` members, and has no element lying in a strict majority of its members.

A *minimum* counterexample has the least number of members among all counterexamples of
height at most `h`, and among those the least universe `ground F = ⋃ F`. Every finite family
over any type can be relabelled into `ℕ` without changing its member count, universe size,
height or frequencies, so for the headline it is enough to minimise over families of finite
sets of naturals.

`Headline` is the PR's title claim, stated exactly: every minimum counterexample of height at
most six has at least `4n + 10` members, where `n` is its universe size. `HeightFive`,
`FranklTwelve` and `VaughanThree` are the external theorems that the PR cites: the height-five
theorem, the Vučković–Živković twelve-element theorem and Vaughan's three-sets theorem.
-/

namespace FranklHeightSix

open Finset

variable {α : Type*} [DecidableEq α]

/-- The universe `U = ⋃ F` of a family. -/
def ground (F : Finset (Finset α)) : Finset α := F.biUnion id

/-- The number of members of `F` containing `x`. -/
def freq (F : Finset (Finset α)) (x : α) : ℕ := (F.filter (x ∈ ·)).card

/-- `F` is closed under binary unions. -/
def UnionClosed (F : Finset (Finset α)) : Prop := ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

/-- `F` has inclusion height at most `h`: every chain of members has at most `h` elements. -/
def HeightLE (F : Finset (Finset α)) (h : ℕ) : Prop :=
  ∀ C ⊆ F, IsChain (· ⊆ ·) (C : Set (Finset α)) → C.card ≤ h

/-- A counterexample of height at most `h` to the empty-set-free strict-majority form of
Frankl's conjecture. -/
structure Counterexample (h : ℕ) (F : Finset (Finset α)) : Prop where
  nonempty : F.Nonempty
  members : ∀ A ∈ F, A.Nonempty
  closed : UnionClosed F
  height : HeightLE F h
  noMajority : ∀ x, 2 * freq F x ≤ F.card

/-- `F` is a minimum counterexample of height at most `h`: fewest members, then smallest
universe, among all counterexamples of height at most `h` over `α`. -/
structure IsMinimum (h : ℕ) (F : Finset (Finset α)) : Prop where
  counterexample : Counterexample h F
  card_le : ∀ G : Finset (Finset α), Counterexample h G → F.card ≤ G.card
  ground_le : ∀ G : Finset (Finset α), Counterexample h G → G.card = F.card →
    (ground F).card ≤ (ground G).card

/-- **PR #138's headline**, stated exactly: every minimum counterexample of height at most six
has at least `4n + 10` members, where `n` is its universe size. -/
def Headline : Prop :=
  ∀ F : Finset (Finset ℕ), IsMinimum 6 F → 4 * (ground F).card + 10 ≤ F.card

/-- The height-five theorem cited by PR #138 (Shimizu; Wang): there is no counterexample of
height at most five. It is an external input, not proved here. -/
def HeightFive : Prop := ∀ G : Finset (Finset ℕ), ¬ Counterexample 5 G

/-- The Vučković–Živković theorem (the twelve-element case of Frankl's union-closed sets
conjecture), cited by PR #138 for the last three size bands: a union-closed family with a nonempty
member, on a universe of at most twelve points, has a point in at least half of its members. It is
an external input, not proved here. -/
def FranklTwelve : Prop :=
  ∀ G : Finset (Finset ℕ), UnionClosed G → (∃ A ∈ G, A.Nonempty) → (ground G).card ≤ 12 →
    ∃ x, G.card ≤ 2 * freq G x

/-- Vaughan's three-sets theorem (2004), cited by PR #138 from the fourth band on
(`EXCLUDE-S3.md`, `s4/`, `s5/`): a union-closed family containing three distinct three-element
sets with a common point has a point in at least half of its members. It is an external input,
not proved here. -/
def VaughanThree : Prop :=
  ∀ G : Finset (Finset ℕ), UnionClosed G → ∀ a : ℕ, ∀ A ∈ G, ∀ B ∈ G, ∀ C ∈ G,
    A ≠ B → A ≠ C → B ≠ C → A.card = 3 → B.card = 3 → C.card = 3 → a ∈ A → a ∈ B → a ∈ C →
      ∃ x, G.card ≤ 2 * freq G x

theorem mem_ground {F : Finset (Finset α)} {x : α} : x ∈ ground F ↔ ∃ A ∈ F, x ∈ A := by
  simp [ground]

theorem subset_ground {F : Finset (Finset α)} {A : Finset α} (hA : A ∈ F) : A ⊆ ground F :=
  fun _ hx => mem_ground.2 ⟨A, hA, hx⟩

theorem freq_mono {F G : Finset (Finset α)} (h : G ⊆ F) (x : α) : freq G x ≤ freq F x :=
  card_le_card (filter_subset_filter _ h)

/-- Members containing `x` plus members avoiding `x` make up the family. -/
theorem freq_add_avoid (F : Finset (Finset α)) (x : α) :
    freq F x + (F.filter (x ∉ ·)).card = F.card :=
  card_filter_add_card_filter_not _

/-- The union of a nonempty subfamily of a union-closed family is a member. -/
theorem UnionClosed.biUnion_mem {F : Finset (Finset α)} (hF : UnionClosed F) :
    ∀ {G : Finset (Finset α)}, G ⊆ F → G.Nonempty → G.biUnion id ∈ F := by
  intro G
  induction G using Finset.induction_on with
  | empty => intro _ h; exact absurd h (by simp)
  | insert A G hA ih =>
    intro hsub _
    rw [biUnion_insert]
    rcases G.eq_empty_or_nonempty with rfl | hne
    · simpa using hsub (mem_insert_self A ∅)
    · exact hF _ (hsub (mem_insert_self A G)) _ (ih ((subset_insert A G).trans hsub) hne)

theorem UnionClosed.mono_filter {F : Finset (Finset α)} (hF : UnionClosed F)
    (p : Finset α → Prop) [DecidablePred p] (hp : ∀ A B, p A → p B → p (A ∪ B)) :
    UnionClosed (F.filter p) := by
  intro A hA B hB
  rw [mem_filter] at hA hB ⊢
  exact ⟨hF _ hA.1 _ hB.1, hp _ _ hA.2 hB.2⟩

theorem UnionClosed.ground_mem {F : Finset (Finset α)} (hF : UnionClosed F) (hne : F.Nonempty) :
    ground F ∈ F :=
  hF.biUnion_mem subset_rfl hne

omit [DecidableEq α] in
theorem HeightLE.mono {F G : Finset (Finset α)} {h : ℕ} (hF : HeightLE F h) (hG : G ⊆ F) :
    HeightLE G h :=
  fun C hC hch => hF C (hC.trans hG) hch

/-- A chain of members together with a member containing all of them is again a chain. -/
theorem isChain_insert_top {C : Finset (Finset α)} {T : Finset α}
    (hC : IsChain (· ⊆ ·) (C : Set (Finset α))) (hT : ∀ A ∈ C, A ⊆ T) :
    IsChain (· ⊆ ·) ((insert T C : Finset (Finset α)) : Set (Finset α)) := by
  rw [coe_insert]
  exact hC.insert fun B hB _ => Or.inr (hT B hB)

omit [DecidableEq α] in
/-- In a chain of distinct finite sets, distinct members have distinct sizes. -/
theorem card_injOn_chain {C : Finset (Finset α)} (hC : IsChain (· ⊆ ·) (C : Set (Finset α))) :
    Set.InjOn card (C : Set (Finset α)) := by
  intro A hA B hB hcard
  by_contra hne
  rcases hC hA hB hne with h | h
  · exact hne (eq_of_subset_of_card_le h hcard.ge)
  · exact hne (eq_of_subset_of_card_le h hcard.le).symm

omit [DecidableEq α] in
/-- If every member has between `lo` and `hi` points, the height is at most `hi + 1 - lo`. -/
theorem heightLE_of_card_bounds {F : Finset (Finset α)} {lo hi : ℕ}
    (hlo : ∀ A ∈ F, lo ≤ A.card) (hhi : ∀ A ∈ F, A.card ≤ hi) : HeightLE F (hi + 1 - lo) := by
  intro C hCF hC
  have hmaps : Set.MapsTo card (C : Set (Finset α)) (Icc lo hi : Finset ℕ) := by
    intro A hA
    simp only [coe_Icc, Set.mem_Icc]
    exact ⟨hlo A (hCF hA), hhi A (hCF hA)⟩
  have := card_le_card_of_injOn card hmaps (card_injOn_chain hC)
  simpa using this

end FranklHeightSix
