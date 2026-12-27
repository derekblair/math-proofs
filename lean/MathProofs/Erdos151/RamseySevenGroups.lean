import MathProofs.Erdos151.RamseyEightLedger
import MathProofs.Erdos151.RamseyEightPairCut
import MathProofs.Erdos151.RamseySideBudget

/-! With seven blanks and nineteen singletons one group is full
and all five other groups have size three. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SevenBlanks
open Frozen EightBlanks

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6} {x y : Point}

structure Layout (A : SimpleGraph Point) (L : Point → Label) (a : Fin 6) : Prop where
  rows : Rows A L
  cover : CoversBlanks A L
  seven : (blank L).card = 7
  full : (group L a).card = 4
  rest : ∀ b ∈ univ.erase a, (group L b).card = 3

theorem layout (h : Rows A L) (c : CoversBlanks A L)
    (seven : (blank L).card = 7) (p : (once L).card = 19) :
    ∃ a, Layout A L a := by
  have low := (edge_bounds 3 (by decide) h.blanks).2
  rw [seven] at low
  change 12 ≤ mass A (blank L) at low
  have three (i : Fin 6) (_ : i ∈ univ) : 3 ≤ (group L i).card := by
    by_cases few : mass A (blank L) < 16
    · have := h.affine_budget c i 4 6 (fun j _ => seven_sparse_line h seven few j)
      omega
    have := h.affine_budget c i 5 10 (fun j _ => h.seven_line seven j)
    omega
  obtain ⟨i,full⟩ : ∃ i, (group L i).card = 4 := by
    by_contra! no
    have small (i : Fin 6) (_ : i ∈ univ) : (group L i).card ≤ 3 := by
      have := h.private_cap i
      have := no i
      omega
    have := sum_le_sum small
    rw [← Frozen.private_total,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at this
    omega
  refine ⟨i,h,c,seven,full,?_⟩
  intro j m
  have each (k) (_ : k ∈ (univ.erase i).erase j) := three k (mem_univ _)
  have count := sum_le_sum each
  rw [sum_const,smul_eq_mul,card_erase_of_mem m,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin] at count
  rw [Frozen.private_total,← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ m] at p
  have := three j (mem_univ _)
  omega

theorem Layout.full_hits (u : Layout A L a) (m : x ∈ blank L) :
    1 ≤ (neighborsIn A (group L a) x).card := by
  obtain ⟨small,ind⟩ := u.rows.private_part a
  by_contra! none
  have avoid (y) (j : y ∈ group L a) : ¬ A.Adj x y :=
    fun e => (not_le.mpr none) (card_pos.mpr ⟨y,mem_neighbors.mpr ⟨j,e⟩⟩)
  have := small.cap _ (insert_subset (mem_union_left _ m) subset_union_right)
    (ind.insert_with avoid)
  rw [card_insert_of_notMem (disjoint_left.mp (blank_disjoint L a) m),u.full] at this
  omega

theorem Layout.degrees (u : Layout A L a) (m : x ∈ blank L) :
    1 ≤ (neighborsIn A (blank L) x).card ∧ (neighborsIn A (blank L) x).card ≤ 3 := by
  have low := (edge_bounds 2 (by decide) (u.rows.blanks.away m)).1
  change (dual A (blank L) x).card < 6 at low
  have := dual_size (G := A) m
  have := u.seven
  exact ⟨by omega,u.rows.blanks.deg m⟩

theorem Layout.room (u : Layout A L a) (m : x ∈ blank L) :
    (neighborsIn A (blank L) x).card + (neighborsIn A (once L) x).card ≤ 8 := by
  have dis : Disjoint (blank L) (once L) := (disjoint_union_left.mp (Frozen.parts L).2).1
  have room := links_mono (G := A) (U := {x}) (subset_univ (blank L ∪ once L))
  rw [links_flip,links_split dis,links_flip A univ] at room
  simp only [links,sum_singleton] at room
  exact room.trans (u.rows.thin.deg (mem_univ _))

theorem Layout.missed (u : Layout A L a) (m : x ∈ blank L)
    (zero : (neighborsIn A (group L b) x).card = 0) :
    (neighborsIn A (blank L) x).card + (neighborsIn A (once L) x).card ≤ 7 := by
  have hit := card_pos.mpr (u.cover b x m)
  have space := u.rows.row_budget_on b {x}
  simp only [links,sum_singleton,card_singleton] at space
  have eq := private_sum A L x
  rw [← add_sum_erase _ _ (mem_univ b)] at eq
  omega

theorem Layout.busy (u : Layout A L a) (m : x ∈ blank L)
    (sat : (neighborsIn A (blank L) x).card + (neighborsIn A (once L) x).card = 8)
    (i : Fin 6) : 1 ≤ (neighborsIn A (group L i) x).card := by
  by_contra! none
  have := u.missed m (b := i) (by omega)
  omega

end Erdos151.MarkSums.SevenBlanks
