import MathProofs.Erdos151.RamseySixSingleKept

/-! Four copies on one side already require twenty units there.
With three copies on each side at most sixteen vertices can be kept. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks Full

variable {A : SimpleGraph Point} {L : Point → Label} {K : Label}

namespace Profile

theorem single_four (p : HighSix.Profile A L) (k : K.card = 3)
    (all : block L K = triples L) (four : (cls L K).card = 4) :
    20 + mass A (triples L) ≤ 2*mass A (triples L) + links A (triples L) (twice L) := by
  let C := cls L K
  let R := cls L (other K)
  have ne : K ≠ other K := by
    intro e
    have u : (0 : Fin 6) ∈ K ↔ (0 : Fin 6) ∈ other K := by rw [← e]
    rw [mem_other] at u
    tauto
  have dis : Disjoint C R := cls_disjoint ne
  have cover : C ∪ R = triples L := all
  have sub : C ⊆ triples L := fun _ i => block_sub k (mem_union_left _ i)
  have s := sum_le_sum (s := C) fun _ i => p.demand (sub i)
  rw [sum_const,smul_eq_mul,show C.card = 4 from four,sum_add_distrib,← mul_sum] at s
  change 4*5 ≤ 2*links A C (triples L) + links A C (twice L) at s
  have same : links A C (triples L) = links A C R := by
    unfold links
    apply sum_congr rfl
    intro x i
    have eq : neighborsIn A (triples L) x = neighborsIn A R x := by
      refine Subset.antisymm (opposite_class p.rows k i) ?_
      exact filter_subset_filter _ (show R ⊆ triples L from fun _ m =>
        block_sub k (mem_union_right _ m))
    rw [eq]
  have bound := links_mono (G := A) (U := R) sub
  rw [links_flip A (triples L) R] at bound
  have total := links_add (G := A) (U := triples L) dis
  rw [cover,links_self] at total
  have := links_mono (G := A) (U := twice L) sub
  omega

private theorem kept_sizes (p : HighSix.Profile A L) (k : K.card = 3)
    (lo : 2 ≤ (cls L K).card) :
    (kept A L K).card ≤ 13 ∧
    (3 ≤ (cls L K).card → (kept A L K).card ≤ 8) ∧
    (4 ≤ (cls L K).card → (kept A L K).card ≤ 5) := by
  have order (n : ℕ) (h : n ≤ 9) (enough : 6 ≤ n + (cls L K).card) :=
    (edge_bounds n h (adjoin_class (U := kept A L K) p.rows k enough
      (fun _ i => (mem_filter.mp i).2))).1
  refine ⟨?_,?_,?_⟩
  · exact Nat.le_of_lt_succ (show (kept A L K).card < 14 from order 4 (by decide) (by omega))
  · intro three
    exact Nat.le_of_lt_succ (show (kept A L K).card < 9 from order 3 (by decide) (by omega))
  · intro four
    exact Nat.le_of_lt_succ (show (kept A L K).card < 6 from order 2 (by decide) (by omega))

theorem single_impossible (p : HighSix.Profile A L) (k : K.card = 3)
    (all : block L K = triples L) (left : 2 ≤ (cls L K).card)
    (right : 2 ≤ (cls L (other K)).card) (lo : 2 ≤ (fit L K).card)
    (hi : (fit L K).card ≤ 3) : False := by
  have size := block_size L K
  rw [all,p.six] at size
  have big := p.single_mass all lo hi
  have budget := p.single_kept k
  obtain ⟨a,b,c⟩ := p.kept_sizes k left
  obtain ⟨d,e,f⟩ := p.kept_sizes (other_three k) right
  by_cases l : (cls L K).card = 4
  · have := p.single_four k all l
    have := c l.ge
    omega
  by_cases r : (cls L (other K)).card = 4
  · have := p.single_four (other_three k) (by rw [block_other,all]) r
    have := f r.ge
    omega
  have := b (by omega)
  have := e (by omega)
  have := p.single_strict big
  omega

end Profile

end Erdos151.MarkSums.HighSix
