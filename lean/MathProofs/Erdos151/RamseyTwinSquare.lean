import MathProofs.Erdos151.RamseyTwinSupport
import MathProofs.Erdos151.RamseyMissedClasses

/-! Apply the two deletions on both sides of the four-cycle
forced by the eleven-entry cut at 127 edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x a b : Point} {K : Label}
  {r s : Fin 6}

def TwinSquare (A : SimpleGraph Point) (L : Point → Label) : Prop :=
  ∃ x a b, MissedPair A L x a b ∧ Square L (L b) ∧
    ∀ u ∈ block L (L b), ∀ v ∈ block L (L b), u ≠ v → L u = L v →
      TwinCut A u v ∧ Thin A (exclusiveNeighbors A u v ∪ exclusiveNeighbors A v u) 4

private theorem side_cut (p : MissedPair A L x a b) (m : mass A univ = 254)
    (same : ∀ d ∈ twice L, d ≠ x → L d = {r,s})
    (cross : ¬ OnSide {r,s} (L b)) (sq : Square L K)
    (eq : block L K = block L (L b)) {u v : Point}
    (i : u ∈ cls L K) (j : v ∈ cls L K) (ne : u ≠ v) : TwinCut A u v := by
  have h := p.data.rows
  have tight : mass A univ + (twice L).card = 258 := by rw [m,p.data.four]
  have deg (z) (t : z ∈ triples L) := seven_six h p.data.size tight t
  have side (y) (w : y ∈ cls L K) : neighborsIn A (triples L) y = cls L (other K) := by
    have need := p.square same cross y (eq ▸ (show y ∈ block L K from mem_union_left _ w))
    rw [← eq] at need
    have sub : neighborsIn A (block L K) y ⊆ neighborsIn A (triples L) y :=
      filter_subset_filter _ (block_sub sq.three)
    exact eq_of_subset_of_card_le (opposite_class h sq.three w)
      (sq.right.le.trans (need.trans (card_le_card sub)))
  have sub : cls L (other K) ⊆ label A univ u v := by
    intro z t
    have left : z ∈ neighborsIn A (triples L) u := by rwa [side u i]
    have right : z ∈ neighborsIn A (triples L) v := by rwa [side v j]
    exact mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp left).2,(mem_neighbors.mp right).2⟩
  have high (y) (w : y ∈ cls L K) : y ∈ triples L :=
    block_sub sq.three (mem_union_left _ w)
  refine twin_pair h.thin ne (deg u (high u i)) (deg v (high v j)) sq.right sub ?_ ?_
  · have each (z) (t : z ∈ cls L (other K)) := deg z (block_sub sq.three (mem_union_right _ t))
    rw [links,sum_congr rfl each,sum_const,smul_eq_mul,sq.right,m]
  intro z out adj
  obtain ⟨y,w,e⟩ : ∃ y ∈ cls L K, A.Adj y z := adj.elim
    (fun e => ⟨u,i,e⟩) (fun e => ⟨v,j,e⟩)
  have nt : z ∉ triples L := by
    intro t
    exact out (opposite_class h sq.three w (mem_neighbors.mpr ⟨t,e⟩))
  have nd : z ∉ twice L := by
    intro t
    have mem : y ∈ block L (L b) := by rw [← eq]; exact mem_union_left _ w
    have hit := side_opposite h e.symm mem
    by_cases az : z = x
    · rw [az] at hit
      exact p.across (.inr hit)
    rw [same z t az] at hit
    exact cross hit
  have d := seven_degree h p.data.size tight z
  rw [if_neg nt,if_neg nd] at d
  omega

theorem ElevenCut.twin_square (cut : ElevenCut A L) (m : mass A univ = 254) :
    TwinSquare A L := by
  obtain ⟨x,a,b,p,r,s,_,same,cross,_⟩ := cut
  have sq := p.balanced same cross
  refine ⟨x,a,b,p,sq,?_⟩
  intro u i v _ ne equal
  have result : TwinCut A u v := by
    rcases mem_block.mp i with e|e
    · exact side_cut p m same cross sq rfl (mem_cls.mpr e) (mem_cls.mpr (equal.symm.trans e)) ne
    exact side_cut p m same cross sq.flip (block_other L (L b))
      (mem_cls.mpr e) (mem_cls.mpr (equal.symm.trans e)) ne
  exact ⟨result,result.cap p.data.rows (block_sub sq.three i) equal⟩

end Erdos151.MarkSums.TripleBlocks
