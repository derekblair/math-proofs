import MathProofs.Erdos151.RamseyContact104

/-! Charge unresolved pairs to the two sides of the degree-seven deletion.
For disjoint contact sets covering four centers, a common neighbor must be
private to the fifth center. At coverage five the edge itself is forced
unless both endpoints spend a degree deficit. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Contact105
open Frozen Contact104

variable {A : SimpleGraph V} {B : Finset V} {z x y : V}

def covers (A : SimpleGraph V) (B : Finset V) (x y : V) : Prop :=
  Disjoint (neighborsIn A B x) (neighborsIn A B y) ∧
    4 ≤ (neighborsIn A B x ∪ neighborsIn A B y).card

def resolved (A : SimpleGraph V) (B : Finset V) (x y : V) : Prop :=
  A.Adj x y ∨ ∃ a ∈ B, B \ (neighborsIn A B x ∪ neighborsIn A B y) = {a} ∧
    ∃ w ∈ pocket A B a, A.Adj x w ∧ A.Adj y w

def missed (A : SimpleGraph V) (B : Finset V) (x : V) : Prop :=
  x ∉ B ∧ ∃ y ∉ B, covers A B x y ∧ ¬ resolved A B x y

def near (A : SimpleGraph V) (B : Finset V) (z : V) :=
  (neighborsIn A univ z).filter (missed A B)

def far (A : SimpleGraph V) (B : Finset V) (z : V) :=
  (univ \ (B ∪ neighborsIn A univ z)).filter (missed A B)

theorem full (h : Thin A univ 8) (five : B.card = 5)
    (cross : ∀ x, x ∉ B → (neighborsIn A B x).Nonempty)
    (i : x ∉ B) (c : covers A B x y) (d : (neighborsIn A univ x).card = 8) :
    resolved A B x y := by
  by_cases e : A.Adj x y
  · exact .inl e
  have ne : y ≠ x := by
    intro eq
    subst y
    obtain ⟨a,m⟩ := cross x i
    exact disjoint_left.mp c.1 m m
  -- Apply the degree bound in the deletion of y to x.
  have k : x ∈ dual A univ y := mem_dual.mpr ⟨mem_univ x,Ne.symm ne,fun a => e a.symm⟩
  have cap := (h.away (mem_univ y)).deg k
  have split := degree_split k
  obtain ⟨w,m⟩ := card_pos.mp (show 0 < (label A univ y x).card by omega)
  obtain ⟨_,ey,ex⟩ := mem_label.mp m
  have out : w ∉ B := fun a => disjoint_left.mp c.1 (mem_neighbors.mpr ⟨a,ex⟩)
    (mem_neighbors.mpr ⟨a,ey⟩)
  let C := neighborsIn A B x ∪ neighborsIn A B y
  have sub : C ⊆ B := union_subset (filter_subset _ _) (filter_subset _ _)
  have rest : (B \ C).card ≤ 1 := by
    rw [card_sdiff_of_subset sub,five]
    have : 4 ≤ C.card := c.2
    omega
  have incl : neighborsIn A B w ⊆ B \ C := by
    intro t u
    obtain ⟨v,f⟩ := mem_neighbors.mp u
    refine mem_sdiff.mpr ⟨v,?_⟩
    intro r
    rcases mem_union.mp r with r|r
    · exact h.tf (mem_univ x) (mem_univ w) (mem_univ t) ex (mem_neighbors.mp r).2 f
    exact h.tf (mem_univ y) (mem_univ w) (mem_univ t) ey (mem_neighbors.mp r).2 f
  obtain ⟨a,p⟩ := cross w out
  have one := eq_of_subset_of_card_le (singleton_subset_iff.mpr (incl p))
    (by rw [card_singleton]; exact rest)
  have single : neighborsIn A B w = {a} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr p)
      (by rw [card_singleton]; exact (card_le_card incl).trans rest)).symm
  exact .inr ⟨a,(mem_neighbors.mp p).1,one.symm,w,
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,out⟩,single⟩,ex,ey⟩

theorem both (i : x ∉ B) (j : y ∉ B) (c : covers A B x y)
    (bad : ¬ resolved A B x y) : missed A B x ∧ missed A B y := by
  refine ⟨⟨i,y,j,c,bad⟩,j,x,i,⟨c.1.symm,by rw [union_comm]; exact c.2⟩,?_⟩
  rintro (e|⟨a,u,t,w,p,f,g⟩)
  · exact bad (.inl e.symm)
  rw [union_comm] at t
  exact bad (.inr ⟨a,u,t,w,p,g,f⟩)

theorem charge (h : Thin A univ 8) (five : B.card = 5)
    (cross : ∀ x, x ∉ B → (neighborsIn A B x).Nonempty) (T : Finset V) :
    links A T univ + (T.filter (missed A B)).card ≤ T.card * 8 := by
  have point (x) (_ : x ∈ T) : (neighborsIn A univ x).card +
      (if missed A B x then 1 else 0) ≤ 8 := by
    have := h.deg (mem_univ x)
    split
    · rename_i m
      obtain ⟨i,y,_,c,bad⟩ := m
      have small : (neighborsIn A univ x).card ≠ 8 := fun d => bad (full h five cross i c d)
      omega
    omega
  have u := sum_le_sum point
  rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul] at u
  exact u

structure Geometry (A : SimpleGraph V) (B : Finset V) (z : V) : Prop where
  near_bound : mass A univ + 2 * (near A B z).card ≤ mass A (dual A univ z) + 112
  far_bound : mass A univ + mass A (dual A univ z) + 2 * (far A B z).card ≤
    2 * links A B univ + 352
  all_bound : mass A univ + (near A B z).card + (far A B z).card ≤ links A B univ + 232
  top : mass A univ = 270 → ∀ x ∉ B, ∀ y ∉ B, covers A B x y → resolved A B x y
  special : 268 ≤ mass A univ → mass A (dual A univ z) = 160 →
    ∀ x ∈ dual A univ z, x ∉ B → ∀ y ∈ dual A univ z, y ∉ B →
      covers A B x y → resolved A B x y

theorem geometry (h : Thin A univ 8) (ind : Independent A B)
    (five : B.card = 5) (root : z ∈ B) (seven : (neighborsIn A univ z).card = 7)
    (cross : ∀ x, x ∉ B → (neighborsIn A B x).Nonempty) : Geometry A B z := by
  let U := neighborsIn A univ z
  let T := univ \ (B ∪ U)
  have dis : Disjoint B U :=
    disjoint_left.mpr fun _ i j => ind root i (mem_neighbors.mp j).2
  have n : T.card = 22 := by
    unfold T U
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_union_of_disjoint dis,five,seven]
  have low := charge h five cross U
  rw [show U.card = 7 from seven] at low
  change rowsum A univ z + (near A B z).card ≤ _ at low
  have high := charge h five cross T
  rw [n] at high
  change links A T univ + (far A B z).card ≤ _ at high
  have total : links A T univ + links A (B ∪ U) univ = mass A univ :=
    sum_sdiff (f := fun x => (neighborsIn A univ x).card) (subset_univ (B ∪ U))
  rw [links_add dis] at total
  change links A T univ + (links A B univ + rowsum A univ z) = mass A univ at total
  have split := h.mass_split (mem_univ z)
  have centers := (budget h ind five root seven cross).centers
  have sides {x} (m : missed A B x) : x ∈ near A B z ∪ far A B z := by
    by_cases e : x ∈ U
    · exact mem_union_left _ (mem_filter.mpr ⟨e,m⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,
      fun j => (mem_union.mp j).elim m.1 e⟩,m⟩)
  have diff {x y} (i : x ∉ B) (c : covers A B x y) : x ≠ y := by
    rintro rfl
    obtain ⟨a,p⟩ := cross x i
    exact disjoint_left.mp c.1 p p
  refine ⟨by omega,by omega,by omega,?_,?_⟩
  · intro mass270 x i y j c
    by_contra bad
    obtain ⟨a,b⟩ := both i j c bad
    have le := card_union_le (near A B z) (far A B z)
    exact diff i c (card_le_one_iff.mp (by omega) (sides a) (sides b))
  intro mass268 cut x u i y v j c
  by_contra bad
  have inside {w} (t : w ∈ dual A univ z) (m : missed A B w) : w ∈ far A B z :=
    (mem_union.mp (sides m)).resolve_left (fun s =>
      (mem_dual.mp t).2.2 (mem_neighbors.mp (mem_filter.mp s).1).2)
  obtain ⟨a,b⟩ := both i j c bad
  exact diff i c (card_le_one_iff.mp (by omega) (inside u a) (inside v b))

end Erdos151.Contact105
