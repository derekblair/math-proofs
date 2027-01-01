import MathProofs.Erdos151.RamseyCutDoubleCenter
import MathProofs.Erdos151.RamseyLowPairs

/-! The two leaves draw at least four units between them from
three available units. They share a payer of degree at least six,
so at least one leaf attains its deletion bound. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks.CutDouble
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x y z a d : Point}

set_option maxHeartbeats 800000 in
theorem shared (q : CutDouble A L x) (i : a ∈ triples L)
    (j : y ∈ triples L) (k : z ∈ triples L) (ne : y ≠ z) (ay : A.Adj a y) (az : A.Adj a z)
    (l : (neighborsIn A (triples L) y).card = 1)
    (r : (neighborsIn A (triples L) z).card = 1) :
    ∃ d, 0 < spare A L d ∧ A.Adj y d ∧ A.Adj z d ∧
      ((∑ w ∈ neighborsIn A univ y, spare A L w) = 2 ∨
       (∑ w ∈ neighborsIn A univ z, spare A L w) = 2) := by
  have p := q.data
  let Y := neighborsIn A univ y
  let Z := neighborsIn A univ z
  let C := Y ∩ Z
  have out : x ∉ (Y \ Z) ∪ Z := by
    intro m
    rcases mem_union.mp m with u|v
    · exact (q.away j).2 (mem_neighbors.mp (mem_sdiff.mp u).1).2.symm
    exact (q.away k).2 (mem_neighbors.mp v).2.symm
  have cap := sum_le_sum_of_subset (f := spare A L) (subset_univ (insert x ((Y \ Z) ∪ Z)))
  rw [sum_insert out,sum_union sdiff_disjoint,q.one,p.budget] at cap
  have eq := sum_sdiff (f := spare A L) (show C ⊆ Y from inter_subset_left)
  have diff : Y \ C = Y \ Z := by ext w; simp only [C,mem_sdiff,mem_inter]; tauto
  rw [diff] at eq
  have left := spare_row p.rows p.edge y
  have right := spare_row p.rows p.edge z
  rw [mem_triple.mp j,l] at left
  rw [mem_triple.mp k,r] at right
  have pos : (∑ w ∈ C, spare A L w) ≠ 0 := by
    unfold Y Z at cap eq
    omega
  obtain ⟨d,m,paid⟩ : ∃ d ∈ C, 0 < spare A L d := by
    by_contra! no
    exact pos (sum_eq_zero fun w t => Nat.eq_zero_of_le_zero (no w t))
  have yd := (mem_neighbors.mp (mem_inter.mp m).1).2
  have zd := (mem_neighbors.mp (mem_inter.mp m).2).2
  have center : a ∈ C := mem_inter.mpr ⟨mem_neighbors.mpr ⟨mem_univ _,ay.symm⟩,
    mem_neighbors.mpr ⟨mem_univ _,az.symm⟩⟩
  have zero := p.no_spare q.two.ge q.miss i
  have da : d ≠ a := by intro e; rw [e,zero] at paid; omega
  have sub : C ⊆ label A univ y z := fun _ u => mem_label.mpr
    ⟨mem_univ _,(mem_neighbors.mp (mem_inter.mp u).1).2,(mem_neighbors.mp (mem_inter.mp u).2).2⟩
  have upper := LowPairs.common p.rows.thin ne (q.six j).le (q.six k).le (by decide)
  have pair : C = {d,a} := by
    have := card_le_card sub
    exact (eq_of_subset_of_card_le (insert_subset m (singleton_subset_iff.mpr center))
      (by rw [card_pair_eq_two_iff.mpr da]; omega)).symm
  rw [pair,sum_pair da,zero] at eq
  have common : 1 < (label A univ d a).card := one_lt_card.mpr
    ⟨y,mem_label.mpr ⟨mem_univ _,yd.symm,ay⟩,z,mem_label.mpr ⟨mem_univ _,zd.symm,az⟩,ne⟩
  have bound := LowPairs.common p.rows.thin da (le_refl (neighborsIn A univ d).card)
    (q.six i).le (by have := min_five p.rows.thin d; omega)
  have low : spare A L d ≤ 2 := by unfold spare; omega
  unfold Y Z at cap eq
  exact ⟨d,paid,yd,zd,by omega⟩

set_option maxHeartbeats 800000 in
theorem payer (q : CutDouble A L x) (i : a ∈ triples L)
    (j : y ∈ triples L) (k : z ∈ triples L) (ne : y ≠ z) (ay : A.Adj a y) (az : A.Adj a z)
    (l : (neighborsIn A (triples L) y).card = 1)
    (pay : 0 < spare A L d) (yd : A.Adj y d) (zd : A.Adj z d)
    (tight : (∑ w ∈ neighborsIn A univ y, spare A L w) = 2) :
    mass A (dual A univ y) = 166 ∧ spare A L d = 2 := by
  have p := q.data
  have cut := cut_account p.rows y
  rw [p.edge,q.six j,l,tight] at cut
  have m : mass A (dual A univ y) = 166 := by omega
  have dy := q.six j
  have dz := q.six k
  have dx : (neighborsIn A univ x).card = 7 := by
    have one := q.one
    rw [spare,if_neg (show x ∉ triples L by rw [mem_triple,q.two] <;> decide)] at one
    omega
  have n : (dual A univ y).card = 27 := by
    have := dual_size (G := A) (mem_univ y)
    rw [card_univ,Fintype.card_fin] at this
    omega
  have yz := p.rows.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) ay az
  have a₁ : z ∈ dual A univ y := mem_dual.mpr ⟨mem_univ _,ne.symm,yz⟩
  have a₂ : x ∈ dual A univ y :=
    mem_dual.mpr ⟨mem_univ _,(q.away j).1,fun e => (q.away j).2 e.symm⟩
  have a₃ : x ∈ dual A (dual A univ y) z :=
    mem_dual.mpr ⟨a₂,(q.away k).1,fun e => (q.away k).2 e.symm⟩
  have ad : a ≠ d := by
    intro e
    rw [← e,p.no_spare q.two.ge q.miss i] at pay
    omega
  have common : 1 < (label A univ y z).card := one_lt_card.mpr
    ⟨a,mem_label.mpr ⟨mem_univ _,ay.symm,az.symm⟩,d,mem_label.mpr ⟨mem_univ _,yd,zd⟩,ad⟩
  have := degree_split a₁
  have := degree_split a₂
  have := (p.rows.thin.away (mem_univ y)).low83 n m a₁ (by omega) a₃
  have cap : (label A univ y x).card ≤ 1 := by omega
  have near (w) (edge : A.Adj y w) (pos : 0 < spare A L w) : w ∈ label A univ y x := by
    have wx : w ≠ x := fun eq => (q.away j).2 (eq ▸ edge.symm)
    exact mem_label.mpr ⟨mem_univ _,edge,(p.exhaust q.two.ge q.miss).2 w wx pos⟩
  have zero (w) (u : w ∈ (neighborsIn A univ y).erase d) : spare A L w = 0 := by
    by_contra pos
    have e := (mem_neighbors.mp (mem_erase.mp u).2).2
    exact (mem_erase.mp u).1 (card_le_one_iff.mp cap (near w e (Nat.pos_of_ne_zero pos))
      (near d yd pay))
  have win : d ∈ neighborsIn A univ y := mem_neighbors.mpr ⟨mem_univ _,yd⟩
  rw [← add_sum_erase _ _ win,sum_eq_zero zero,add_zero] at tight
  exact ⟨m,tight⟩

end Erdos151.MarkSums.TripleBlocks.CutDouble
