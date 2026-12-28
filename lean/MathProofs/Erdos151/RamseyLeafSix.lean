import MathProofs.Erdos151.RamseyLeafChain

/-! There must be a sixth six. Its three neighbors in the path
and the isolated vertex raise the sum of the five degrees to nine. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point}

variable {b c : Point}

theorem need_six (p : Five A L) (t : Chain A L x b c y z) :
    Balance A ∧ 4 ≤ ns A x + ns A y + ns A z := by
  have := (p.reach (p.sub t.tx) (p.sub t.ty) (p.sub t.tz) t.xy t.xz t.yz).1
  have := card_le_card (seen_sub A x y z)
  have := (degree_counts p.rows.thin p.edges p.floor).2
  have nx := (p.extra_one x).2
  have ny := (p.extra_one y).2
  have nz := (p.extra_one z).2
  rw [t.dx] at nx
  rw [t.dy] at ny
  rw [t.dz] at nz
  rcases p.distribution with n|q
  · omega
  have := q.six
  exact ⟨q,by omega⟩

theorem remaining_six (p : Five A L) (q : Balance A) :
    ∃ v ∈ sixes A, v ∉ triples L ∧ ns A v = 3 ∧ links A (triples L) (sixes A) = 9 := by
  obtain ⟨v,i,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (triples L).card < (sixes A).card by rw [p.size,q.six]; decide)
  have dis : Disjoint {v} (triples L) := disjoint_singleton_left.mpr out
  have eq : {v} ∪ triples L = sixes A := eq_of_subset_of_card_le
    (union_subset (singleton_subset_iff.mpr i) p.sub)
    (by rw [card_union_of_disjoint dis,card_singleton,p.size,q.six] <;> omega)
  have cuts := links_join (G := A) dis
  rw [eq,p.three_edges,links,sum_singleton] at cuts
  have zero : mass A {v} = 0 := links_independent (ActiveCuts.one_independent A v)
  have lower : (neighborsIn A (triples L) v).card ≤ (neighborsIn A (sixes A) v).card :=
    card_le_card (filter_subset_filter _ p.sub)
  have total := links_add (G := A) (U := sixes A) dis
  rw [eq,links_self] at total
  have single : links A {v} (sixes A) = ns A v := by rw [links,sum_singleton]
  rw [single] at total
  have := q.six
  have := q.at_six i
  refine ⟨v,i,out,?_⟩
  unfold ns at total ⊢
  rcases p.six_mass with m|m <;> constructor <;> omega

theorem nine (p : Five A L) (t : Chain A L x b c y z) :
    ns A x + ns A b + ns A c + ns A y + ns A z = 9 := by
  obtain ⟨_,_,_,_,n⟩ := p.remaining_six (p.need_six t).1
  have xc := (mem_dual.mp t.xc).2.1.symm
  have yb := (mem_dual.mp t.byEnd).2.1
  have xy := (mem_dual.mp t.xy).2.1.symm
  have d : Disjoint ({x,c} : Finset Point) {y,b} := by
    rw [disjoint_left]
    intro w i j
    simp only [mem_insert,mem_singleton] at i j
    rcases i with rfl|rfl
    · exact j.elim xy t.xb.ne
    exact j.elim t.cy.ne t.bc.ne.symm
  have off : Disjoint (({x,c} : Finset Point) ∪ {y,b}) {z} := by
    apply Disjoint.symm
    rw [disjoint_singleton_left]
    simp only [mem_union,mem_insert,mem_singleton]
    exact fun i => i.elim (fun l => l.elim (mem_dual.mp t.xz).2.1 (mem_dual.mp t.cz).2.1)
      (fun r => r.elim (mem_dual.mp t.yz).2.1 (mem_dual.mp t.bz).2.1)
  rw [t.all,links_add off,links_add d] at n
  simp only [links,sum_pair xc,sum_pair yb,sum_singleton] at n
  unfold ns
  omega

end Erdos151.MarkSums.WalkDeficit.Five
