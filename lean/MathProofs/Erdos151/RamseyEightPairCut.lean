import MathProofs.Erdos151.RamseySevenLimit

/-! A double on two groups of three forces a cut of order thirteen
if each of its blank neighbors misses the first group. The minimum
degree of the cut rules out a second blank missing that group. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.EightBlanks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

private theorem adjacent_misses (h : Rows A L) {a : Fin 6} (ga : (group L a).card = 3)
    {x y : Point} (mx : x ∈ blank L) (my : y ∈ blank L) (ne : y ≠ x)
    (cx : (neighborsIn A (group L a) x).card = 0)
    (cy : (neighborsIn A (group L a) y).card = 0) : A.Adj x y := by
  obtain ⟨small,ind⟩ := h.private_part a
  have avoid {u} (c : (neighborsIn A (group L a) u).card = 0) :
      ∀ v ∈ group L a, ¬ A.Adj u v := by
    intro v i e
    exact (not_nonempty_iff_eq_empty.mpr (card_eq_zero.mp c)) ⟨v,mem_neighbors.mpr ⟨i,e⟩⟩
  by_contra no
  have free : Independent A (insert y (insert x (group L a))) := by
    apply (ind.insert_with (avoid cx)).insert_with
    intro v j
    rcases mem_insert.mp j with rfl|i
    · exact fun e => no e.symm
    exact avoid cy v i
  have cap := small.cap _ (insert_subset (mem_union_left _ my)
    (insert_subset (mem_union_left _ mx) subset_union_right)) free
  have out : y ∉ insert x (group L a) := fun j =>
    disjoint_left.mp (blank_disjoint L a) my ((mem_insert.mp j).resolve_left ne)
  rw [card_insert_of_notMem out,card_insert_of_notMem
    (disjoint_left.mp (blank_disjoint L a) mx),ga] at cap
  omega

theorem no_large_pair (h : Rows A L) (eight : (blank L).card = 8) {a b : Fin 6} {z : Point}
    (ne : a ≠ b) (lab : L z = {a,b}) (ga : (group L a).card = 3) (gb : (group L b).card = 3)
    (ca : links A (blank L) (group L a) = 7)
    (rep : ∃ x ∈ blank L, 2 ≤ (neighborsIn A (group L a) x).card)
    (miss : ∀ x ∈ blank L, A.Adj z x → (neighborsIn A (group L a) x).card = 0) : False := by
  have hit : ¬ Silent A L z := by
    intro silent
    have := (h.silent_cost ne lab silent).1
    omega
  have pos : 0 < (neighborsIn A (blank L) z).card := Nat.one_le_iff_ne_zero.mpr hit
  obtain ⟨x,i⟩ := card_pos.mp pos
  obtain ⟨mx,zx⟩ := mem_neighbors.mp i
  have cx := miss x mx zx
  let D := (blank L).erase x
  let S := D ∪ (group L a ∪ group L b)
  have sub : D ⊆ blank L := erase_subset _ _
  have cut : Thin A S 4 := by
    apply h.lower ne lab sub
    intro y u zy
    obtain ⟨d,my⟩ := mem_erase.mp u
    exact h.thin.tf (mem_univ z) (mem_univ x) (mem_univ y) zx zy
      (adjacent_misses h ga mx my d cx (miss y my zy))
  have seven : D.card = 7 := by
    unfold D
    rw [card_erase_of_mem mx,eight]
  have size : S.card = 13 := by
    have dis := (disjoint_union_right.mpr ⟨blank_disjoint L a,blank_disjoint L b⟩).mono_left sub
    unfold S
    rw [card_union_of_disjoint dis,card_union_of_disjoint (groups_disjoint ne),seven,ga,gb]
  have out : x ∉ S := by
    intro j
    rcases mem_union.mp j with u|u
    · exact (mem_erase.mp u).1 rfl
    rcases mem_union.mp u with v|v
    · exact disjoint_left.mp (blank_disjoint L a) mx v
    exact disjoint_left.mp (blank_disjoint L b) mx v
  have each (y) (j : y ∈ D) : 1 ≤ (neighborsIn A (group L a) y).card := by
    by_contra! few
    obtain ⟨d,my⟩ := mem_erase.mp j
    have xy := adjacent_misses h ga mx my d cx (by omega)
    have into : insert x (neighborsIn A S y) ⊆ neighborsIn A (blank L ∪ group L b) y := by
      intro v u
      rcases mem_insert.mp u with rfl|w
      · exact mem_neighbors.mpr ⟨mem_union_left _ mx,xy.symm⟩
      obtain ⟨r,e⟩ := mem_neighbors.mp w
      refine mem_neighbors.mpr ⟨?_,e⟩
      rcases mem_union.mp r with v₁|v₁
      · exact mem_union_left _ (sub v₁)
      rcases mem_union.mp v₁ with v₂|v₂
      · exact ((not_le.mpr few) (card_pos.mpr ⟨v,mem_neighbors.mpr ⟨v₂,e⟩⟩)).elim
      exact mem_union_right _ v₂
    have upper := (card_le_card into).trans ((h.private_part b).1.deg (mem_union_left _ my))
    rw [card_insert_of_notMem (show x ∉ neighborsIn A S y from
      fun j => out (mem_neighbors.mp j).1)] at upper
    have ys : y ∈ S := mem_union_left _ j
    have := (cut.away ys).excludes (ramsey_four _)
    have := dual_size (G := A) ys
    omega
  obtain ⟨r,mr,big⟩ := rep
  have different : r ≠ x := by rintro rfl; omega
  have strict := sum_lt_sum each ⟨r,mem_erase.mpr ⟨different,mr⟩,big⟩
  rw [sum_const,smul_eq_mul,seven,mul_one] at strict
  change 7 < links A D (group L a) at strict
  have := links_mono (G := A) (U := group L a) sub
  omega

end Erdos151.MarkSums.EightBlanks
