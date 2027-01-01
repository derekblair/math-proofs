import MathProofs.Erdos151.RamseyPocket91Test
import MathProofs.Erdos151.RamseyColor103

/-! The short contact test reduced to the graph on the surviving 26
vertices. The two layouts and the empty special case concern only this
induced graph. No assumption on a spanning copy or an ambient edge
count is used. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Contact109
open ActiveCuts.RowMasks ActiveCuts.RowMasks.Color103 Frozen Frozen.PocketSum

def first : List ℕ :=
  [6304016, 7873056, 4736064, 6326400, 8684033, 8672258, 10885124, 8528136,
   18169985, 16846866, 17858596, 17850440, 34079329, 33622147, 33687844,
   34276376, 12624640, 21020864, 37749104, 25202694, 41946370, 50331723,
   458767, 1638640, 2756352, 3469312]

def second : List ℕ :=
  [5247248, 6300192, 6341696, 7899264, 10895873, 8553474, 8660996, 8524552,
   17064065, 17858706, 18157604, 16859208, 34079873, 34275650, 34081044,
   33620524, 12626944, 20979888, 37750096, 25194504, 41944585, 50331678,
   458767, 1638640, 2756352, 3469312]

/-- Four independent centers in S. The six vertices of P realize the
six pairs of centers. Every other outsider has one center. -/
structure Cut {V : Type} [DecidableEq V] (G : SimpleGraph V) (S C P : Finset V) : Prop where
  thin : Thin G S 7
  size : S.card = 26
  centers : C ⊆ S
  four : C.card = 4
  ind : Independent G C
  degrees : ∀ a ∈ C, (neighborsIn G S a).card = 7
  outside : P ⊆ S \ C
  six : P.card = 6
  pairs : P.image (neighborsIn G C) = C.powersetCard 2
  single : ∀ x ∈ (S \ C) \ P, (neighborsIn G C x).card = 1

/-- The two enumeration obligations of §255. The second clause needs
only the existence of a seventh outsider independent of the pairs. -/
structure Cover : Prop where
  small : ∀ {V : Type} [DecidableEq V] {G : SimpleGraph V} {S C P : Finset V},
    Cut G S C P → mass G S ≤ 158 →
    ∃ f : ℕ → V, Layout G S first f ∨ Layout G S second f
  special : ∀ {V : Type} [DecidableEq V] {G : SimpleGraph V} {S C P : Finset V},
    Cut G S C P → mass G S = 160 →
    ∀ I ⊆ S \ C, Independent G I → I.card = 7 → P ⊆ I → False

theorem of_pair {G : SimpleGraph (Fin 34)} {B : Finset (Fin 34)} {z : Fin 34}
    (p : PairShape G B z) :
    Cut G (dual G univ z) (B.erase z) (pairVertices G B z) := by
  refine ⟨p.thin.away (mem_univ z), p.cut.2.1, ?_, ?_,
    p.ind.subset (erase_subset z B), fun a i => (p.cut.2.2 a i).1,
    filter_subset _ _, p.count, ?_, ?_⟩
  · intro x i
    exact mem_dual.mpr ⟨mem_univ _, (mem_erase.mp i).1, p.ind p.root (mem_erase.mp i).2⟩
  · rw [card_erase_of_mem p.root, p.five]
  · rw [← p.pairs]
    ext K
    constructor
    · intro i
      obtain ⟨x, u, rfl⟩ := mem_image.mp i
      exact mem_image.mpr ⟨x, u, (centers_only
        (show x ∈ others G B z from (mem_filter.mp u).1)).symm⟩
    intro i
    obtain ⟨x, u, rfl⟩ := mem_image.mp i
    exact mem_image.mpr ⟨x, u, centers_only
      (show x ∈ others G B z from (mem_filter.mp u).1)⟩
  · intro x i
    exact one_center (show x ∈ privatePart G B z from i)

/-- Six candidate rows suffice for the contradiction at a seven.
The test follows at any lower bound on the original degree sum. -/
theorem contact (cover : Cover)
    (one : spokeCheck'' 7 6 first = true) (two : spokeCheck'' 7 6 second = true)
    (m : ℕ) : PocketContactTest m := by
  intro G B z p _ _ _ _ _ window
  have cut := of_pair p
  rcases window with low | ⟨e, I, sub, ind, size, pairs, _⟩
  · have d : 6 ≤ (neighborsIn G univ z).card := by rw [p.cut.1]; decide
    obtain ⟨f, left | right⟩ := cover.small cut low
    · exact not_lt_of_ge d (left.spoke_bound p.thin (mem_univ z) (spokeCheck_of_list one))
    · exact not_lt_of_ge d (right.spoke_bound p.thin (mem_univ z) (spokeCheck_of_list two))
  · exact cover.special cut e I sub ind size pairs

theorem contact258 (cover : Cover)
    (one : spokeCheck'' 7 6 first = true) (two : spokeCheck'' 7 6 second = true) :
    PocketContactTest 258 :=
  contact cover one two 258

end Erdos151.Contact109
