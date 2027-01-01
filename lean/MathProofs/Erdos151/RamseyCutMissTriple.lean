import MathProofs.Erdos151.RamseyCutMissTripleLeaves
import MathProofs.Erdos151.RamseyOrder83

/-! Delete the missed triple. Each leaf of a three-vertex block
loses a neighbor. The 83-edge cut implies that neither loses two.
The leaves therefore use the same double. Deleting a leaf gives
another 83-edge cut, now with the other leaf losing two neighbors. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point}

namespace CutMissTriple

theorem at_most_one (h : Thin A univ 8) (cut : mass A (dual A univ x) = 166)
    (dx : (neighborsIn A univ x).card = 6) (dy : (neighborsIn A univ y).card = 6)
    (dz : (neighborsIn A univ z).card = 6) (xy : ¬ A.Adj x y) (xz : ¬ A.Adj x z)
    (yz : ¬ A.Adj y z) (yx : y ≠ x) (zx : z ≠ x) (zy : z ≠ y)
    (common : (label A univ x z).Nonempty) : (label A univ x y).card ≤ 1 := by
  have n : (dual A univ x).card = 27 := by
    have := dual_size (G := A) (mem_univ x)
    rw [card_univ,Fintype.card_fin] at this
    omega
  have i : y ∈ dual A univ x := mem_dual.mpr ⟨mem_univ _,yx,xy⟩
  have j : z ∈ dual A univ x := mem_dual.mpr ⟨mem_univ _,zx,xz⟩
  have k : z ∈ dual A (dual A univ x) y := mem_dual.mpr ⟨j,zy,yz⟩
  by_contra! many
  have := degree_split i
  have := degree_split j
  have := card_pos.mpr common
  have := (h.away (mem_univ x)).low83 n cut i (by omega) k
  omega

theorem six (p : Seven127 A L) (big : 2 ≤ (L x).card)
    (miss : ¬ (neighborsIn A (triples L) x).Nonempty) (i : y ∈ triples L) :
    (neighborsIn A univ y).card = 6 := by
  have zero := p.no_spare big miss i
  rw [spare,if_pos i] at zero
  have := p.rows.degree y
  have := mem_triple.mp i
  omega

theorem leaf (p : Seven127 A L) (many : 3 ≤ (twice L).card)
    (i : x ∈ triples L) (miss : ¬ (neighborsIn A (triples L) x).Nonempty)
    (j : y ∈ triples L) (k : z ∈ triples L) (ne : y ≠ z) (apart : ¬ A.Adj y z)
    (one : (neighborsIn A (triples L) y).card = 1)
    (other_one : (neighborsIn A (triples L) z).card = 1) :
    mass A (dual A univ y) = 166 ∧
      ∃ d, spare A L d = 2 ∧ A.Adj x d ∧ A.Adj y d := by
  have three := mem_triple.mp i
  have big : 2 ≤ (L x).card := by omega
  have cut : mass A (dual A univ x) = 166 := by
    rcases p.miss_cut big miss with h|h
    · have := h.1; omega
    exact h.2.2
  have no (v) (m : v ∈ triples L) : ¬ A.Adj x v :=
    fun e => miss ⟨v,mem_neighbors.mpr ⟨m,e⟩⟩
  have diff (v) (h : (neighborsIn A (triples L) v).card = 1) : v ≠ x := by
    intro eq
    rw [eq] at h
    exact miss (card_pos.mp (by omega))
  have meet (v) (m : v ∈ twice L) : A.Adj x v :=
    p.all_others big miss m (by
      have two : (L v).card = 2 := (mem_filter.mp m).2
      intro eq
      rw [← eq] at two
      omega)
  obtain ⟨e,m,ze⟩ := p.leaf_double many k other_one
  have dy := six p big miss j
  have cap := at_most_one p.rows.thin cut (six p big miss i) dy (six p big miss k)
    (no y j) (no z k) apart (diff y one) (diff z other_one) ne.symm
    ⟨e,mem_label.mpr ⟨mem_univ _,meet e m,ze⟩⟩
  obtain ⟨d,u,yd⟩ := p.leaf_double many j one
  have xd := meet d u
  have member : d ∈ label A univ x y := mem_label.mpr ⟨mem_univ _,xd,yd⟩
  have win : d ∈ neighborsIn A univ y := mem_neighbors.mpr ⟨mem_univ _,yd⟩
  have zero (w) (r : w ∈ (neighborsIn A univ y).erase d) : spare A L w = 0 := by
    by_contra pos
    have wy := (mem_neighbors.mp (mem_erase.mp r).2).2
    have wx : w ≠ x := fun eq => no y j (eq ▸ wy.symm)
    have xw := (p.exhaust big miss).2 w wx (Nat.pos_of_ne_zero pos)
    exact (mem_erase.mp r).1 (card_le_one_iff.mp cap
      (mem_label.mpr ⟨mem_univ _,xw,wy⟩) member)
  have pay : (∑ w ∈ neighborsIn A univ y, spare A L w) = spare A L d := by
    rw [← add_sum_erase _ _ win,sum_eq_zero zero,add_zero]
  have need := spare_row p.rows p.edge y
  have account := cut_account p.rows y
  have := mem_triple.mp j
  have := p.cut_double_cap many u
  have := p.edge
  exact ⟨by omega,d,by omega,xd,yd⟩

end CutMissTriple

theorem Seven127.no_cut_missed_triple (p : Seven127 A L) (many : 3 ≤ (twice L).card)
    (floor : 40 ≤ ∑ z, (L z).card) (i : x ∈ triples L)
    (miss : ¬ (neighborsIn A (triples L) x).Nonempty) : False := by
  have big : 2 ≤ (L x).card := by have := mem_triple.mp i; omega
  obtain ⟨a,c,size⟩ := p.cut_small_center many floor big miss
  obtain ⟨y,j,z,k,ne,ay,az,l,r⟩ := c.cut_leaves p.rows size
  have apart := p.rows.thin.tf (mem_univ a) (mem_univ y) (mem_univ z) ay az
  obtain ⟨cut,d,sd,xd,yd⟩ := CutMissTriple.leaf p many i miss j k ne apart l r
  obtain ⟨_,f,sf,_,zf⟩ := CutMissTriple.leaf p many i miss k j ne.symm
    (fun e => apart e.symm) r l
  have eq := p.cut_unique many sd.ge sf.ge
  subst f
  have no (v) (m : v ∈ triples L) : ¬ A.Adj x v :=
    fun e => miss ⟨v,mem_neighbors.mpr ⟨m,e⟩⟩
  have xy : x ≠ y := fun eq => no a c.mem (eq.symm ▸ ay.symm)
  have xz : x ≠ z := fun eq => no a c.mem (eq.symm ▸ az.symm)
  have ad : a ≠ d := fun eq => no a c.mem (eq.symm ▸ xd)
  have cap := CutMissTriple.at_most_one p.rows.thin cut
    (CutMissTriple.six p big miss j) (CutMissTriple.six p big miss k)
    (CutMissTriple.six p big miss i) apart (fun e => no y j e.symm)
    (fun e => no z k e.symm) ne.symm xy xz ⟨d,mem_label.mpr ⟨mem_univ _,yd,xd⟩⟩
  exact ad (card_le_one_iff.mp cap (mem_label.mpr ⟨mem_univ _,ay.symm,az.symm⟩)
    (mem_label.mpr ⟨mem_univ _,yd,zf⟩))

end Erdos151.MarkSums.TripleBlocks
