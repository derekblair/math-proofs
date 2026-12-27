import MathProofs.Erdos151.RamseyShortPockets
import MathProofs.Erdos151.RamseyOutsideIncidence
import MathProofs.Erdos151.RamseyThreeGroups
import Mathlib.Combinatorics.Hall.Finite

/-! A degree-seven deletion on the short row leaves four pockets
and one outside vertex for each pair of remaining centers. Each
pair of pockets has a matching saturating both. Within three pockets,
the three corresponding pair vertices require at least four contacts. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Frozen

variable {A : SimpleGraph (Fin 34)} {B : Finset (Fin 34)} {z a b x : Fin 34}

/-- The outsiders of the cut that are not in a single pocket. -/
def pairVertices (A : SimpleGraph (Fin 34)) (B : Finset (Fin 34)) (z : Fin 34) :=
  (dual A univ z \ B.erase z).filter fun x => (neighborsIn A B x).card ≠ 1

private theorem outside_row (u : x ∈ dual A univ z \ B.erase z) :
    x ∉ B ∧ neighborsIn A B x ⊆ B.erase z := by
  obtain ⟨v,w⟩ := mem_sdiff.mp u
  obtain ⟨_,ne,no⟩ := mem_dual.mp v
  refine ⟨fun i => w (mem_erase.mpr ⟨ne,i⟩),?_⟩
  intro y i
  obtain ⟨j,e⟩ := mem_neighbors.mp i
  exact mem_erase.mpr ⟨by rintro rfl; exact no e.symm,j⟩

/-- The 22 outsiders have at most 28 contacts and at most 16 singletons.
Consequently all six nonsingletons have exactly two contacts. -/
private theorem contact_count (cut : SevenCut A B z) (ind : Independent A B)
    (five : B.card = 5) (cross : ∀ x, x ∉ B → (neighborsIn A B x).Nonempty)
    (m : z ∈ B) :
    (pairVertices A B z).card = 6 ∧
    ∀ x ∈ pairVertices A B z, (neighborsIn A B x).card = 2 := by
  let T := dual A univ z \ B.erase z
  have four : (B.erase z).card = 4 := by rw [card_erase_of_mem m,five]
  have sub : B.erase z ⊆ dual A univ z := fun _ i =>
    mem_dual.mpr ⟨mem_univ _,(mem_erase.mp i).1,ind m (mem_erase.mp i).2⟩
  have size : T.card = 22 := by
    unfold T
    rw [card_sdiff_of_subset sub,cut.2.1,four]
  have priv : T.filter (fun x => (neighborsIn A B x).card = 1) ⊆
      (B.erase z).biUnion (pocket A B) := by
    intro x u
    obtain ⟨v,one⟩ := mem_filter.mp u
    obtain ⟨y,e⟩ := card_eq_one.mp one
    obtain ⟨out,inc⟩ := outside_row v
    rw [e,singleton_subset_iff] at inc
    exact mem_biUnion.mpr ⟨y,inc,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,out⟩,e⟩⟩
  have small := (card_le_card priv).trans (card_biUnion_le_card_mul (B.erase z)
    (pocket A B) 4 (fun y i => (cut.2.2 y i).2.le))
  rw [four] at small
  have total : (T.filter fun x => (neighborsIn A B x).card = 1).card +
      (pairVertices A B z).card = T.card :=
    card_filter_add_card_filter_not (s := T) (p := fun x => (neighborsIn A B x).card = 1)
  have upper : (∑ x ∈ T, (neighborsIn A B x).card) ≤ 28 := by
    have zero : neighborsIn A T z = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x i
      obtain ⟨j,e⟩ := mem_neighbors.mp i
      exact (mem_dual.mp (mem_sdiff.mp j).1).2.2 e
    have deg (y) (i : y ∈ B.erase z) : (neighborsIn A T y).card ≤ 7 :=
      (card_le_card (filter_subset_filter (A.Adj y) sdiff_subset)).trans (cut.2.2 y i).1.le
    have cap := sum_le_sum deg
    rw [sum_const,smul_eq_mul,four] at cap
    rw [incidence_flip,← add_sum_erase B _ m,zero,card_empty,zero_add]
    exact cap
  have each (x) (u : x ∈ T) :
      1 + (if (neighborsIn A B x).card ≠ 1 then 1 else 0) ≤ (neighborsIn A B x).card := by
    have := card_pos.mpr (cross x (outside_row u).1)
    split <;> omega
  have low := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← card_filter] at low
  change T.card + (pairVertices A B z).card ≤ _ at low
  refine ⟨by omega,?_⟩
  intro x i
  obtain ⟨u,ne⟩ := mem_filter.mp i
  have pos := card_pos.mpr (cross x (outside_row u).1)
  by_contra diff
  have strict := sum_lt_sum each ⟨x,u,by rw [if_pos ne]; omega⟩
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← card_filter] at strict
  change T.card + (pairVertices A B z).card < _ at strict
  omega

/-- Adjoin every unused center of B, including the deleted one. -/
private theorem spare_centers (h : Thin A univ 8) (ind : Independent A B)
    (five : B.card = 5) {I K : Finset (Fin 34)} (sub : K ⊆ B)
    (out : ∀ x ∈ I, x ∉ B) (free : Independent A I)
    (used : ∀ x ∈ I, neighborsIn A B x ⊆ K) : I.card ≤ 3 + K.card := by
  have sep : Disjoint I (B \ K) :=
    disjoint_left.mpr fun x i j => out x i (mem_sdiff.mp j).1
  have both : Independent A (I ∪ (B \ K)) := by
    apply free.combine (ind.subset sdiff_subset)
    intro x i y j e
    exact (mem_sdiff.mp j).2 (used x i (mem_neighbors.mpr ⟨(mem_sdiff.mp j).1,e⟩))
  have cap := h.cap _ (subset_univ _) both
  rw [card_union_of_disjoint sep,card_sdiff_of_subset sub,five] at cap
  omega

private theorem distinct_pairs (cut : SevenCut A B z) (h : Thin A univ 8)
    (ind : Independent A B) (five : B.card = 5)
    (two : ∀ x ∈ pairVertices A B z, (neighborsIn A B x).card = 2) :
    Set.InjOn (neighborsIn A B) ↑(pairVertices A B z) := by
  intro x i y j eq
  by_contra ne
  have sz := two x i
  obtain ⟨a,v⟩ := card_pos.mp (show 0 < (neighborsIn A B x).card by omega)
  have center := (outside_row (mem_filter.mp i).1).2 v
  let I := insert x (insert y (pocket A B a))
  have data (u) (p : u ∈ I) :
      u ∉ B ∧ a ∈ neighborsIn A B u ∧ neighborsIn A B u ⊆ neighborsIn A B x := by
    rcases mem_insert.mp p with rfl|t
    · exact ⟨(outside_row (mem_filter.mp i).1).1,v,Subset.rfl⟩
    rcases mem_insert.mp t with rfl|q
    · exact ⟨(outside_row (mem_filter.mp j).1).1,eq ▸ v,eq.symm.subset⟩
    rw [(mem_filter.mp q).2]
    exact ⟨(in_pocket q).1,mem_singleton_self _,singleton_subset_iff.mpr v⟩
  have free : Independent A I := by
    apply (neighbors_independent h.tf (mem_univ a)).subset
    intro u p
    exact mem_neighbors.mpr ⟨mem_univ _,(mem_neighbors.mp (data u p).2.1).2.symm⟩
  have cap := spare_centers h ind five (K := neighborsIn A B x) (filter_subset _ _)
    (fun u p => (data u p).1) free (fun u p => (data u p).2.2)
  have no (u) (p : u ∈ pairVertices A B z) : u ∉ pocket A B a := by
    intro q
    exact (mem_filter.mp p).2 (by rw [(mem_filter.mp q).2,card_singleton])
  have nx : x ∉ insert y (pocket A B a) := fun p => (mem_insert.mp p).elim ne (no x i)
  unfold I at cap
  rw [card_insert_of_notMem nx,card_insert_of_notMem (no y j),(cut.2.2 a center).2,sz] at cap
  omega

structure PairShape (A : SimpleGraph (Fin 34)) (B : Finset (Fin 34)) (z : Fin 34) : Prop where
  cut : SevenCut A B z
  thin : Thin A univ 8
  ind : Independent A B
  five : B.card = 5
  root : z ∈ B
  count : (pairVertices A B z).card = 6
  two : ∀ x ∈ pairVertices A B z, (neighborsIn A B x).card = 2
  inj : Set.InjOn (neighborsIn A B) ↑(pairVertices A B z)
  pairs : (pairVertices A B z).image (neighborsIn A B) = (B.erase z).powersetCard 2

theorem SevenCut.pair_shape (cut : SevenCut A B z) (h : Thin A univ 8)
    (ind : Independent A B) (five : B.card = 5)
    (cross : ∀ x, x ∉ B → (neighborsIn A B x).Nonempty) (m : z ∈ B) :
    PairShape A B z := by
  obtain ⟨count,two⟩ := contact_count cut ind five cross m
  have inj := distinct_pairs cut h ind five two
  refine ⟨cut,h,ind,five,m,count,two,inj,eq_of_subset_of_card_le ?_ ?_⟩
  · intro K i
    obtain ⟨x,j,rfl⟩ := mem_image.mp i
    exact mem_powersetCard.mpr ⟨(outside_row (mem_filter.mp j).1).2,two x j⟩
  rw [card_image_of_injOn inj,count,card_powersetCard,card_erase_of_mem m,five] <;> decide

theorem PairShape.unique (p : PairShape A B z) (i : a ∈ B.erase z)
    (j : b ∈ B.erase z) (ne : a ≠ b) :
    ∃! x, x ∈ pairVertices A B z ∧ neighborsIn A B x = {a,b} := by
  have t : ({a,b} : Finset (Fin 34)) ∈ (B.erase z).powersetCard 2 :=
    mem_powersetCard.mpr ⟨insert_subset i (singleton_subset_iff.mpr j),
      card_pair_eq_two_iff.mpr ne⟩
  rw [← p.pairs] at t
  obtain ⟨x,u,e⟩ := mem_image.mp t
  exact ⟨x,⟨u,e⟩,fun _ r => p.inj r.1 u (r.2.trans e.symm)⟩

private theorem pockets_disjoint (A : SimpleGraph (Fin 34)) (B : Finset (Fin 34)) (ne : a ≠ b) :
    Disjoint (pocket A B a) (pocket A B b) := by
  apply disjoint_left.mpr
  intro u i j
  exact ne (singleton_inj.mp ((mem_filter.mp i).2.symm.trans (mem_filter.mp j).2))

private theorem shared_center (h : Thin A univ 8) {y : Fin 34}
    (u : a ∈ neighborsIn A B x) (v : a ∈ neighborsIn A B y) : ¬ A.Adj x y :=
  h.tf (mem_univ a) (mem_univ x) (mem_univ y) (mem_neighbors.mp u).2.symm
    (mem_neighbors.mp v).2.symm

/-- The pair vertex augments any independent set in the two pockets. -/
theorem PairShape.joint (p : PairShape A B z) (i : a ∈ B.erase z)
    (j : b ∈ B.erase z) (ne : a ≠ b) : Thin A (pocket A B a ∪ pocket A B b) 4 := by
  obtain ⟨x,⟨u,e⟩,_⟩ := p.unique i j ne
  refine ⟨(p.thin.restrict (subset_univ _)).tf,?_⟩
  intro I s ind
  have data (y) (v : y ∈ I) :
      y ∉ B ∧ (neighborsIn A B y = {a} ∨ neighborsIn A B y = {b}) := by
    rcases mem_union.mp (s v) with q|q
    · exact ⟨(in_pocket q).1,.inl (mem_filter.mp q).2⟩
    exact ⟨(in_pocket q).1,.inr (mem_filter.mp q).2⟩
  have free : Independent A (insert x I) := by
    apply ind.insert_with
    intro y v
    rcases (data y v).2 with r|r
    · exact shared_center p.thin (B := B) (a := a) (by rw [e]; simp) (by rw [r]; simp)
    exact shared_center p.thin (B := B) (a := b) (by rw [e]; simp) (by rw [r]; simp)
  have out (y) (v : y ∈ insert x I) : y ∉ B := by
    rcases mem_insert.mp v with rfl|q
    · exact (outside_row (mem_filter.mp u).1).1
    exact (data y q).1
  have inc (y) (v : y ∈ insert x I) : neighborsIn A B y ⊆ neighborsIn A B x := by
    rcases mem_insert.mp v with rfl|q
    · exact Subset.rfl
    rcases (data y q).2 with r|r <;> rw [r,e,singleton_subset_iff] <;> simp
  have nx : x ∉ I := by
    intro v
    apply (mem_filter.mp u).2
    rcases (data x v).2 with r|r <;> rw [r,card_singleton]
  have cap := spare_centers p.thin p.ind p.five (K := neighborsIn A B x)
    (filter_subset _ _) out free inc
  rw [card_insert_of_notMem nx,p.two x u] at cap
  omega

/-- Hall's condition follows by adjoining the missed vertices on the far side.
The injective choice uses all four vertices of each pocket. -/
theorem PairShape.matching (p : PairShape A B z) (i : a ∈ B.erase z)
    (j : b ∈ B.erase z) (ne : a ≠ b) :
    ∃ f : pocket A B a → Fin 34, Function.Injective f ∧
      ∀ x, f x ∈ neighborsIn A (pocket A B b) x.val := by
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun x : pocket A B a =>
    neighborsIn A (pocket A B b) x.val)).mp
  intro S
  let U := S.image Subtype.val
  let V := S.biUnion fun x => neighborsIn A (pocket A B b) x.val
  let W := pocket A B b \ V
  have left : U ⊆ pocket A B a := by
    intro x v
    obtain ⟨t,_,rfl⟩ := mem_image.mp v
    exact t.property
  have right : W ⊆ pocket A B b := sdiff_subset
  have sub : V ⊆ pocket A B b := by
    intro x v
    obtain ⟨_,_,q⟩ := mem_biUnion.mp v
    exact (mem_neighbors.mp q).1
  have free : Independent A (U ∪ W) := by
    apply ((pocket_ind p.thin p.ind a).subset (left.trans subset_union_left)).combine
      ((pocket_ind p.thin p.ind b).subset (right.trans subset_union_left))
    intro x v y w e
    obtain ⟨t,r,rfl⟩ := mem_image.mp v
    exact (mem_sdiff.mp w).2 (mem_biUnion.mpr ⟨t,r,mem_neighbors.mpr ⟨right w,e⟩⟩)
  have cap := (p.joint i j ne).cap _ (union_subset_union left right) free
  have size : U.card = S.card := card_image_of_injective _ Subtype.val_injective
  have dis := ((pockets_disjoint A B ne).mono_left left).mono_right right
  rw [card_union_of_disjoint dis,size] at cap
  have count : W.card + V.card = 4 :=
    (card_sdiff_add_card_eq_card sub).trans (p.cut.2.2 b j).2
  change S.card ≤ V.card
  omega

/-- Retain the pair vertices supported on a specified set of centers. -/
def pairsWithin (A : SimpleGraph (Fin 34)) (B : Finset (Fin 34)) (z : Fin 34)
    (K : Finset (Fin 34)) :=
  (pairVertices A B z).filter fun x => neighborsIn A B x ⊆ K

variable {K : Finset (Fin 34)}

theorem PairShape.count_within (p : PairShape A B z) (sub : K ⊆ B.erase z) :
    (pairsWithin A B z K).card = K.card.choose 2 := by
  have eq : (pairsWithin A B z K).image (neighborsIn A B) = K.powersetCard 2 := by
    ext R
    constructor
    · intro i
      obtain ⟨x,u,rfl⟩ := mem_image.mp i
      obtain ⟨v,w⟩ := mem_filter.mp u
      exact mem_powersetCard.mpr ⟨w,p.two x v⟩
    intro i
    obtain ⟨v,w⟩ := mem_powersetCard.mp i
    have j : R ∈ (B.erase z).powersetCard 2 := mem_powersetCard.mpr ⟨v.trans sub,w⟩
    rw [← p.pairs] at j
    obtain ⟨x,u,rfl⟩ := mem_image.mp j
    exact mem_image_of_mem _ (mem_filter.mpr ⟨u,v⟩)
  have inj : Set.InjOn (neighborsIn A B) ↑(pairsWithin A B z K) :=
    fun _ i _ j => p.inj (mem_filter.mp i).1 (mem_filter.mp j).1
  rw [← card_image_of_injOn inj,eq,card_powersetCard]

/-- Within a triple, any two pair vertices share a center. -/
theorem PairShape.triple (p : PairShape A B z) (sub : K ⊆ B.erase z) (three : K.card = 3) :
    Thin A (K.biUnion (pocket A B) ∪ pairsWithin A B z K) 6 ∧
    Independent A (pairsWithin A B z K) := by
  constructor
  · refine ⟨(p.thin.restrict (subset_univ _)).tf,?_⟩
    intro I s free
    have data (x) (u : x ∈ I) : x ∉ B ∧ neighborsIn A B x ⊆ K := by
      rcases mem_union.mp (s u) with i|i
      · obtain ⟨a,j,t⟩ := mem_biUnion.mp i
        exact ⟨(in_pocket t).1,by rw [(mem_filter.mp t).2,singleton_subset_iff]; exact j⟩
      obtain ⟨v,w⟩ := mem_filter.mp i
      exact ⟨(outside_row (mem_filter.mp v).1).1,w⟩
    have cap := spare_centers p.thin p.ind p.five (sub.trans (erase_subset _ _))
      (fun x i => (data x i).1) free (fun x i => (data x i).2)
    rw [three] at cap
    exact cap
  intro x y u v e
  obtain ⟨i,a⟩ := mem_filter.mp u
  obtain ⟨j,b⟩ := mem_filter.mp v
  have dis : Disjoint (neighborsIn A B x) (neighborsIn A B y) :=
    disjoint_left.mpr fun _ r s => shared_center p.thin r s e
  have bound := card_le_card (union_subset a b)
  rw [card_union_of_disjoint dis,p.two x i,p.two y j,three] at bound
  omega

private theorem pockets_miss_pairs (A : SimpleGraph (Fin 34)) (B : Finset (Fin 34))
    (z : Fin 34) (K : Finset (Fin 34)) :
    Disjoint (K.biUnion (pocket A B)) (pairsWithin A B z K) := by
  apply disjoint_left.mpr
  intro x i j
  obtain ⟨_,_,v⟩ := mem_biUnion.mp i
  exact (mem_filter.mp (mem_filter.mp j).1).2 (by rw [(mem_filter.mp v).2,card_singleton])

/-- The four pocket vertices and three pair vertices cannot all be
independent. The only possible contact is with the opposite pair. -/
theorem PairShape.opposite (p : PairShape A B z) (sub : K ⊆ B.erase z)
    (three : K.card = 3) (i : a ∈ K) (u : x ∈ pairsWithin A B z K)
    (away : a ∉ neighborsIn A B x) : (neighborsIn A (pocket A B a) x).Nonempty := by
  have inc : pocket A B a ⊆ K.biUnion (pocket A B) :=
    fun _ q => mem_biUnion.mpr ⟨a,i,q⟩
  have eq (y) (v : y ∈ pairsWithin A B z K) (no : a ∉ neighborsIn A B y) :
      neighborsIn A B y = K.erase a := by
    obtain ⟨w,r⟩ := mem_filter.mp v
    refine eq_of_subset_of_card_le ?_ ?_
    · intro b j
      exact mem_erase.mpr ⟨fun e => no (e ▸ j),r j⟩
    rw [card_erase_of_mem i,three,p.two y w] <;> decide
  obtain ⟨h,free⟩ := p.triple sub three
  by_contra none
  have both : Independent A (pocket A B a ∪ pairsWithin A B z K) := by
    apply ((pocket_ind p.thin p.ind a).subset subset_union_left).combine free
    intro t j y v e
    have no : a ∉ neighborsIn A B y := fun k =>
      shared_center p.thin (x := t) (by rw [(mem_filter.mp j).2]; exact mem_singleton_self _) k e
    have same := p.inj (mem_filter.mp v).1 (mem_filter.mp u).1
      ((eq y v no).trans (eq x u away).symm)
    subst y
    exact none ⟨t,mem_neighbors.mpr ⟨j,e.symm⟩⟩
  have bound := h.cap _ (union_subset_union inc (Subset.refl _)) both
  have sep := (pockets_miss_pairs A B z K).mono_left inc
  rw [card_union_of_disjoint sep,(p.cut.2.2 a (sub i)).2,p.count_within sub,three] at bound
  exact (by decide : ¬ 4 + Nat.choose 3 2 ≤ 6) bound

/-- After deleting the neighbors of the three pair vertices, at most
eight of the twelve pocket vertices can remain. -/
theorem PairShape.triple_contacts (p : PairShape A B z) (sub : K ⊆ B.erase z)
    (three : K.card = 3) :
    4 ≤ links A (pairsWithin A B z K) (K.biUnion (pocket A B)) := by
  let U := K.biUnion (pocket A B)
  let Z := pairsWithin A B z K
  have part : (K : Set (Fin 34)).PairwiseDisjoint (pocket A B) :=
    fun _ _ _ _ ne => pockets_disjoint A B ne
  have size : U.card = 12 := by
    have four (a) (i : a ∈ K) := (p.cut.2.2 a (sub i)).2
    unfold U
    rw [card_biUnion part,sum_congr rfl four,sum_const,smul_eq_mul,three]
  have count : Z.card = 3 := by
    unfold Z
    rw [p.count_within sub,three]
  have sep : Disjoint U Z := pockets_miss_pairs A B z K
  have rest : (U ∪ Z) \ Z = U := by
    ext x
    rw [mem_sdiff,mem_union]
    exact ⟨fun i => i.1.resolve_right i.2,fun i => ⟨.inl i,disjoint_left.mp sep i⟩⟩
  obtain ⟨h,free⟩ := p.triple sub three
  have bound := h.outside_incidence (by decide) (U := Z) subset_union_right
    (Subset.refl Z) free
  change ((U ∪ Z) \ Z).card < cutoff (6 - Z.card) + links A Z ((U ∪ Z) \ Z) at bound
  rw [rest,count,size] at bound
  change 12 < 9 + links A Z U at bound
  change 4 ≤ links A Z U
  omega

end Erdos151.Frozen
