import MathProofs.Erdos151.RamseySixDistinct

/-! A double leaves independence cap four on the blanks it misses
together with its two private groups. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks.PairCut
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6}
  {x y z u v w d f l : Point}

abbrev hits (A : SimpleGraph Point) (L : Point → Label) (x : Point) (a : Fin 6) :=
  (neighborsIn A (group L a) x).card

abbrev deg (A : SimpleGraph Point) (L : Point → Label) (x : Point) :=
  (neighborsIn A (blank L) x).card

structure Data (A : SimpleGraph Point) (L : Point → Label) (a b : Fin 6) (d : Point) :
    Prop extends SixBudget A L where
  diff : a ≠ b
  lab : L d = {a,b}

theorem Data.swap (p : Data A L a b d) : Data A L b a d :=
  ⟨p.toSixBudget,p.diff.symm,p.lab.trans (pair_comm _ _)⟩

theorem Data.two (p : Data A L a b d) : (L d).card = 2 := by
  rw [p.lab,card_pair_eq_two_iff.mpr p.diff]

theorem Data.only (p : Data A L a b d) (i : x ∈ blank L) (e : A.Adj d x) :
    ∀ z ∈ (blank L).erase x, ¬ A.Adj d z := by
  intro z j h
  have cap := single_hit p.toSixBudget (x := d) p.two.ge
  exact (mem_erase.mp j).1 (card_le_one_iff.mp cap
    (mem_neighbors.mpr ⟨(mem_erase.mp j).2,h⟩) (mem_neighbors.mpr ⟨i,e⟩))

theorem Data.degree_cut (p : Data A L a b d) {D : Finset Point}
    (sub : D ⊆ blank L) (no : ∀ z ∈ D, ¬ A.Adj d z) (i : x ∈ D) :
    D.card + (group L a).card + (group L b).card ≤
      9 + (neighborsIn A D x).card + hits A L x a + hits A L x b := by
  have r := p.lower p.diff p.lab sub no
  have sep := (disjoint_union_right.mpr ⟨blank_disjoint L a,blank_disjoint L b⟩).mono_left sub
  have ab := groups_disjoint (L := L) p.diff
  have m := mem_union_left (group L a ∪ group L b) i
  have := (r.away m).excludes (ramsey_four _)
  have q := dual_size (G := A) m
  rw [card_union_of_disjoint sep,card_union_of_disjoint ab] at q
  have split := links_split (G := A) (U := {x}) sep
  rw [links_split ab] at split
  simp only [links,sum_singleton] at split
  unfold hits
  omega

theorem Data.live_degree (p : Data A L a b d) (i : x ∈ blank L) (e : A.Adj d x)
    (j : y ∈ blank L) (h : A.Adj y x) :
    (group L a).card + (group L b).card ≤
      3 + deg A L y + hits A L y a + hits A L y b := by
  have bound := p.degree_cut (erase_subset _ _) (p.only i e) (mem_erase.mpr ⟨h.ne,j⟩)
  have eq : neighborsIn A ((blank L).erase x) y = (neighborsIn A (blank L) y).erase x := by
    ext z
    simp only [mem_neighbors,mem_erase,and_assoc]
  rw [eq,card_erase_of_mem (mem_neighbors.mpr ⟨i,h⟩),card_erase_of_mem i,p.six] at bound
  have := card_pos.mpr (show (neighborsIn A (blank L) y).Nonempty from
    ⟨x,mem_neighbors.mpr ⟨i,h⟩⟩)
  unfold deg
  omega

structure Three (A : SimpleGraph Point) (L : Point → Label) (x y z : Point) : Prop where
  sub : ({x,y,z} : Finset Point) ⊆ blank L
  ind : Independent A {x,y,z}
  size : ({x,y,z} : Finset Point).card = 3

theorem Three.two (t : Three A L x y z) (p : SixBudget A L)
    (i : u ∈ group L a)
    (h : ∀ r ∈ ({x,y,z} : Finset Point), neighborsIn A (group L a) r ⊆ {u}) : False := by
  let P := (group L a).erase u
  obtain ⟨cap,ind⟩ := p.private_part a
  have dis := (blank_disjoint L a).mono t.sub (erase_subset u _)
  have avoid {r s} (m : r ∈ ({x,y,z} : Finset Point)) (n : s ∈ P) (e : A.Adj r s) :
      False := (mem_erase.mp n).1 (mem_singleton.mp (h r m
        (mem_neighbors.mpr ⟨(mem_erase.mp n).2,e⟩)))
  have both : Independent A ({x,y,z} ∪ P) := by
    intro r s m n e
    rcases mem_union.mp m with j|j <;> rcases mem_union.mp n with k|k
    · exact t.ind j k e
    · exact avoid j k e
    · exact avoid k j e.symm
    exact ind (mem_erase.mp j).2 (mem_erase.mp k).2 e
  have lim := cap.cap _ (union_subset_union t.sub (erase_subset _ _)) both
  rw [card_union_of_disjoint dis,t.size,show P.card = (group L a).card - 1 from
    card_erase_of_mem i] at lim
  have := p.low a
  omega

theorem Data.meet (p : Data A L a b d) (t : Three A L x y z)
    (no : ∀ r ∈ ({x,y,z} : Finset Point), ¬ A.Adj d r)
    (i : u ∈ group L a) (j : v ∈ group L b) (e : A.Adj w u) (h : A.Adj w v) :
    A.Adj x u ∨ A.Adj y u ∨ A.Adj z u ∨ A.Adj x v ∨ A.Adj y v ∨ A.Adj z v := by
  by_contra! miss
  have uv := p.thin.tf (mem_univ w) (mem_univ u) (mem_univ v) e h
  have ne := disjoint_left.mp (groups_disjoint (L := L) p.diff) i
  have inner : Independent A (insert v {x,y,z}) := by
    apply t.ind.insert_with
    intro r k g
    simp only [mem_insert,mem_singleton] at k
    rcases k with rfl|rfl|rfl
    · exact miss.2.2.2.1 g.symm
    · exact miss.2.2.2.2.1 g.symm
    exact miss.2.2.2.2.2 g.symm
  have avoid : Independent A (insert u (insert v {x,y,z})) := by
    apply inner.insert_with
    intro r k g
    simp only [mem_insert,mem_singleton] at k
    rcases k with rfl|rfl|rfl|rfl
    · exact uv g
    · exact miss.1 g.symm
    · exact miss.2.1 g.symm
    exact miss.2.2.1 g.symm
  have cap := (p.lower p.diff p.lab t.sub no).cap _
    (insert_subset (mem_union_right _ (mem_union_left _ i))
      (insert_subset (mem_union_right _ (mem_union_right _ j)) subset_union_left)) avoid
  have out : u ∉ insert v ({x,y,z} : Finset Point) := by
    intro m
    rcases mem_insert.mp m with rfl|k
    · exact ne j
    exact disjoint_left.mp (blank_disjoint L a) (t.sub k) i
  rw [card_insert_of_notMem out,card_insert_of_notMem (show v ∉ ({x,y,z} : Finset Point) from
    fun m => disjoint_left.mp (blank_disjoint L b) (t.sub m) j),t.size] at cap
  omega

end Erdos151.MarkSums.SixBlanks.PairCut
