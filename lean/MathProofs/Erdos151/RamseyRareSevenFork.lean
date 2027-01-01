import MathProofs.Erdos151.RamseyCutFork
import MathProofs.Erdos151.RamseyRare83

/-! A payer at a leaf sees three distinct triples, including
a tight end. With no payment at either leaf the six vertices
other than the center all give tight deletions. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks.RareSeven
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x y d : Point}

private theorem no_payment (f : Fork A L x) (i : y ∈ neighborsIn A (triples L) x)
    (pay : 0 < spare A L d) (yd : A.Adj y d) : False := by
  obtain ⟨a,j,b,k,e⟩ := f.isolated_edge
  obtain ⟨u,m,ud⟩ : ∃ u ∈ outsideFork L x, A.Adj u d :=
    (f.spend j k e pay).elim (fun l => ⟨a,j,l⟩) (fun r => ⟨b,k,r⟩)
  have unique (v) (n : v ∈ outsideFork L x) (vd : A.Adj v d) : v = u := by
    by_contra ne
    exact f.split.rows.thin.no_triple_tight83 (by simp) (mem_univ u) (mem_univ v)
      (mem_univ y) (mem_univ d) (f.cut_six (mem_sdiff.mp m).1) (f.cut_six (mem_sdiff.mp n).1)
      (f.cut_six (mem_neighbors.mp i).1) (f.end_cut m).2 ne.symm
      (f.apart_leaf i m).1.symm (f.apart_leaf i n).1.symm ud vd yd
  have small := card_insert_le u (neighborsIn A (outsideFork L x) u)
  have deg := (f.partner m).2
  obtain ⟨r,n,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert u (neighborsIn A (outsideFork L x) u)).card < (outsideFork L x).card by
      rw [f.four]
      omega)
  obtain ⟨s,t⟩ := card_pos.mp (show 0 < (neighborsIn A (outsideFork L x) r).card by
    rw [(f.partner n).2]; decide)
  obtain ⟨w,edge⟩ := mem_neighbors.mp t
  rcases f.spend n w edge pay with l|h
  · exact out (mem_insert.mpr (.inl (unique r n l)))
  rw [unique s w h] at edge
  exact out (mem_insert.mpr (.inr (mem_neighbors.mpr ⟨n,edge.symm⟩)))

theorem no_fork (f : Fork A L x) : False := by
  have h := f.split.rows
  refine h.thin.no_seven_tight83 (z := x) (by simp) (subset_univ (triples L)) f.split.size
    (fun _ m => f.cut_six m) ?_
  intro y i ne
  by_cases out : y ∈ outsideFork L x
  · exact (f.end_cut out).2
  have leaf : y ∈ neighborsIn A (triples L) x := by
    have mem : y ∈ block L (L x) := by
      by_contra no
      exact out (mem_sdiff.mpr ⟨i,no⟩)
    rw [f.sides.2.2]
    rcases mem_union.mp mem with j|j
    · exact (ne (card_le_one_iff.mp f.sides.2.1.le j (mem_cls.mpr rfl))).elim
    exact j
  have zero : (∑ d ∈ neighborsIn A univ y, spare A L d) = 0 := by
    apply sum_eq_zero
    intro d m
    by_contra nz
    exact no_payment f leaf (Nat.pos_of_ne_zero nz) (mem_neighbors.mp m).2
  have cut := cut_account h y
  have need := spare_line h y
  rw [f.leaf leaf,zero,f.cut_six i] at cut
  rw [f.leaf leaf,zero,mem_triple.mp i] at need
  have total := spare_total h
  rw [f.split.size] at total
  omega

end Erdos151.MarkSums.TripleBlocks.RareSeven
