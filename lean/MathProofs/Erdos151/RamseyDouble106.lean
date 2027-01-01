import MathProofs.Erdos151.RamseyHot105

/-! Two distinct rows of two doubles cannot both have nine contacts.
All arguments concern the subgraph on the eight doubles. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Double106
open Frozen

abbrev V := Fin 34
abbrev M := Fin 6
variable {A : SimpleGraph V} {L : V → Finset M} {x y : V} {a b : M}

structure Layout (A : SimpleGraph V) (L : V → Finset M) : Prop where
  rows : Rows A L
  full : ∀ a, (group L a).card = 4
  size : (twice L).card = 8
  many : ∀ a, 2 ≤ (through L a).card

def degree (A : SimpleGraph V) (L : V → Finset M) (x : V) :=
  (neighborsIn A (twice L) x).card

def Heavy (A : SimpleGraph V) (L : V → Finset M) (a : M) : Prop :=
  (through L a).card = 2 ∧ 9 ≤ links A (through L a) (twice L)

theorem Layout.unique (h : Layout A L) (i : x ∈ twice L) (same : L x = L y) : x = y := by
  have two := (mem_filter.mp i).2
  obtain ⟨a,j⟩ := card_pos.mp (show 0 < (L x).card by omega)
  by_contra ne
  have bad := h.rows.duplicate ne same two j
  rw [h.full] at bad
  omega

private theorem avoid (h : Layout A L) (i : a ∈ L x) :
    Disjoint (through L a) (neighborsIn A (twice L) x) := by
  refine disjoint_left.mpr fun y j k => ?_
  exact disjoint_left.mp (h.rows.apart x y (mem_neighbors.mp k).2) i (mem_filter.mp j).2

/-- Both marks of a double occur again. The union of the two sets of
doubles contains at least three vertices, none adjacent to this one. -/
theorem Layout.five (h : Layout A L) (i : x ∈ twice L) : degree A L x ≤ 5 := by
  obtain ⟨a,b,ne,lab⟩ := card_eq_two.mp (mem_filter.mp i).2
  have common : (through L a ∩ through L b).card ≤ 1 := by
    have eq (y) (m : y ∈ through L a ∩ through L b) : x = y := by
      obtain ⟨p,q⟩ := mem_inter.mp m
      apply h.unique i
      rw [lab]
      exact eq_of_subset_of_card_le
        (insert_subset (mem_filter.mp p).2 (singleton_subset_iff.mpr (mem_filter.mp q).2))
        (by rw [card_pair_eq_two_iff.mpr ne,(mem_filter.mp (mem_filter.mp p).1).2])
    exact card_le_one_iff.mpr fun {y p} u v => (eq y u).symm.trans (eq p v)
  have dis := disjoint_union_left.mpr
    ⟨avoid h (x := x) (a := a) (by rw [lab]; simp),avoid h (x := x) (a := b) (by rw [lab]; simp)⟩
  have sub : through L a ∪ through L b ∪ neighborsIn A (twice L) x ⊆ twice L :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have size := card_le_card sub
  rw [card_union_of_disjoint dis,h.size] at size
  have := card_union_add_card_inter (through L a) (through L b)
  have := h.many a
  have := h.many b
  unfold degree
  omega

/-- Four distinct pairs cannot all use just three available marks. -/
theorem Layout.hit (h : Layout A L) (i : x ∈ twice L) (big : 4 ≤ degree A L x)
    (miss : b ∉ L x) : ∃ y ∈ through L b, A.Adj x y := by
  by_contra! none
  let U := univ \ insert b (L x)
  have n : U.card = 3 := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,card_insert_of_notMem miss,(mem_filter.mp i).2]
  let S := neighborsIn A (twice L) x
  have sub : S.image L ⊆ U.powersetCard 2 := by
    intro m j
    obtain ⟨y,k,rfl⟩ := mem_image.mp j
    obtain ⟨u,e⟩ := mem_neighbors.mp k
    refine mem_powersetCard.mpr ⟨?_,(mem_filter.mp u).2⟩
    intro c v
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hit
    rcases mem_insert.mp hit with rfl|z
    · exact none y (mem_filter.mpr ⟨u,v⟩) e
    exact disjoint_left.mp (h.rows.apart x y e) z v
  have inj : Set.InjOn L ↑S :=
    fun _ j _ _ eq => h.unique (mem_neighbors.mp j).1 eq
  have count := card_le_card sub
  rw [card_image_of_injOn inj,card_powersetCard,n] at count
  exact (show ¬ 4 ≤ Nat.choose 3 2 by decide) (big.trans count)

theorem Layout.high (h : Layout A L) (p : Heavy A L a) :
    (∀ x ∈ through L a, 4 ≤ degree A L x) ∧ ∃ x ∈ through L a, 5 ≤ degree A L x := by
  obtain ⟨m,total⟩ := p
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp m
  have u : x ∈ through L a := by rw [eq]; simp
  have v : y ∈ through L a := by rw [eq]; simp
  have := h.five (mem_filter.mp u).1
  have := h.five (mem_filter.mp v).1
  unfold links at total
  rw [eq,sum_insert (by simp [ne]),sum_singleton] at total
  change 9 ≤ degree A L x + degree A L y at total
  constructor
  · intro z i
    rw [eq,mem_insert,mem_singleton] at i
    rcases i with rfl|rfl <;> omega
  by_cases big : 5 ≤ degree A L x
  · exact ⟨x,u,big⟩
  exact ⟨y,v,by omega⟩

/-- Adjacent vertices have disjoint neighborhoods. If another double
is missed on both sides it is also deducted from the eight places. -/
private theorem together (h : Layout A L) (e : A.Adj x y)
    (S : Finset V) (sub : neighborsIn A (twice L) x ∪ neighborsIn A (twice L) y ⊆ S) :
    degree A L x + degree A L y ≤ S.card := by
  have dis : Disjoint (neighborsIn A (twice L) x) (neighborsIn A (twice L) y) :=
    disjoint_left.mpr fun _ u v => h.rows.thin.tf (mem_univ _) (mem_univ _) (mem_univ _)
      e (mem_neighbors.mp u).2 (mem_neighbors.mp v).2
  simpa only [card_union_of_disjoint dis,degree] using card_le_card sub

theorem Layout.incompatible (h : Layout A L) (ne : a ≠ b)
    (p : Heavy A L a) (q : Heavy A L b) : False := by
  obtain ⟨high,z,i,five⟩ := h.high p
  have other := (h.high q).1
  have dz := (mem_filter.mp i).1
  have shared : b ∈ L z := by
    by_contra miss
    obtain ⟨y,j,e⟩ := h.hit dz (by omega) miss
    have count := together h e (twice L) (union_subset (filter_subset _ _) (filter_subset _ _))
    rw [h.size] at count
    have := other y j
    omega
  obtain ⟨x,j⟩ := card_pos.mp (show 0 < ((through L a).erase z).card by
    rw [card_erase_of_mem i,p.1]; decide)
  obtain ⟨diff,k⟩ := mem_erase.mp j
  have dx := (mem_filter.mp k).1
  have miss : b ∉ L x := by
    intro hit
    have eq (u) (r : u ∈ through L a) (t : b ∈ L u) : L u = {a,b} :=
      (eq_of_subset_of_card_le (insert_subset (mem_filter.mp r).2 (singleton_subset_iff.mpr t))
        (by rw [(mem_filter.mp (mem_filter.mp r).1).2,card_pair_eq_two_iff.mpr ne])).symm
    exact diff (h.unique dx ((eq x k hit).trans (eq z i shared).symm))
  have big := high x k
  obtain ⟨y,l,e⟩ := h.hit dx big miss
  have sub : neighborsIn A (twice L) x ∪ neighborsIn A (twice L) y ⊆ (twice L).erase z := by
    intro w r
    rcases mem_union.mp r with u|v
    · refine mem_erase.mpr ⟨?_,(mem_neighbors.mp u).1⟩
      rintro rfl
      exact disjoint_left.mp (avoid h (mem_filter.mp k).2) i u
    refine mem_erase.mpr ⟨?_,(mem_neighbors.mp v).1⟩
    rintro rfl
    exact disjoint_left.mp (avoid h (mem_filter.mp l).2) (mem_filter.mpr ⟨dz,shared⟩) v
  have count := together h e _ sub
  rw [card_erase_of_mem dz,h.size] at count
  have := other y l
  omega

end Erdos151.Double106
