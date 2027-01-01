import MathProofs.Erdos151.RamseyPocket115

/-! Test subsets of the six pair vertices before checking all outsiders.
With at most three omissions, the largest forbidden private set needed
in this test has size five. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Pocket115
open ActiveCuts.RowMasks Contact109

variable {V : Type} {G : SimpleGraph V} {S C P : Finset V}

/-- Keep the independent pair vertices outside R. Every independent
private set with all its pair contacts in R can be added to them. -/
def Support [DecidableEq V] (G : SimpleGraph V) (S C P : Finset V) (n : ℕ) : Prop :=
  ∀ R ⊆ P, R.card ≤ n → Independent G (P \ R) →
    ∀ J ⊆ (S \ C) \ P, Independent G J →
      (∀ x ∈ J, neighborsIn G P x ⊆ R) → J.card ≤ 1 + R.card

theorem of_outside [DecidableEq V] (subP : P ⊆ S \ C) (six : P.card = 6)
    (cap : ∀ I ⊆ S \ C, Independent G I → I.card ≤ 7)
    (n : ℕ) : Support G S C P n := by
  intro R sub _ free J inc ind hits
  have sep : Disjoint J (P \ R) := disjoint_left.mpr fun _ a b =>
    (mem_sdiff.mp (inc a)).2 (mem_sdiff.mp b).1
  have cross (x) (i : x ∈ J) (y) (j : y ∈ P \ R) (e : G.Adj x y) : False :=
    (mem_sdiff.mp j).2 (hits x i (mem_neighbors.mpr ⟨(mem_sdiff.mp j).1,e⟩))
  have inside : J ∪ (P \ R) ⊆ S \ C :=
    union_subset (inc.trans sdiff_subset) (sdiff_subset.trans subP)
  have bound := cap _ inside (by
    intro x y a b e
    rcases mem_union.mp a with a|a <;> rcases mem_union.mp b with b|b
    · exact ind a b e
    · exact cross x a y b e
    · exact cross y b x a e.symm
    exact free a b e)
  rw [card_union_of_disjoint sep,card_sdiff_of_subset sub,six] at bound
  omega

theorem support [DecidableEq V] (h : Cut G S C P) (n : ℕ) : Support G S C P n :=
  of_outside h.outside h.six (fun I sub => h.thin.cap I (sub.trans sdiff_subset)) n

/-- With all choices of R the test is exact on the outsiders. -/
theorem iff_outside [DecidableEq V] (subP : P ⊆ S \ C) (six : P.card = 6) :
    Support G S C P 6 ↔ ∀ I ⊆ S \ C, Independent G I → I.card ≤ 7 := by
  refine ⟨?_,fun cap => of_outside subP six cap 6⟩
  intro test I sub free
  have r : P \ I ⊆ P := sdiff_subset
  have left : P \ (P \ I) ⊆ I := by
    intro x i
    obtain ⟨j,k⟩ := mem_sdiff.mp i
    exact Classical.byContradiction fun m => k (mem_sdiff.mpr ⟨j,m⟩)
  have priv : I \ P ⊆ (S \ C) \ P := sdiff_subset_sdiff sub (Subset.refl _)
  have b := test _ r ((card_le_card r).trans six.le) (free.subset left) _ priv
    (free.subset sdiff_subset) (by
      intro x i y j
      obtain ⟨k,e⟩ := mem_neighbors.mp j
      exact mem_sdiff.mpr ⟨k,fun m => free (mem_sdiff.mp i).1 m e⟩)
  have a := card_sdiff_add_card_inter I P
  have c := card_sdiff_add_card_inter P I
  rw [inter_comm P I] at c
  omega

def SupportCover (n : ℕ) : Prop :=
  ∀ {V : Type} {G : SimpleGraph V} {S C P : Finset V}, Cut G S C P →
    mass G S ≤ 160 → Restrictions G S C P → Support G S C P n →
    ∃ t ∈ Pocket113.entries, ∃ f, Layout G S t.1 f

theorem cover {n : ℕ} (test : SupportCover n) : Cover := by
  intro V G S C P h m r
  exact test h m r (support h n)

end Erdos151.Pocket115
