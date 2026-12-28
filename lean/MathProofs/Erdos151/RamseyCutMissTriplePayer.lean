import MathProofs.Erdos151.RamseyCutMissTriplePaths

/-! Each leaf has a single payer. Sharing one payer of cost two
contradicts the cut at a leaf. Sharing a costlier payer contradicts
the common neighbor bound at the center. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks.CutMissTriple
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x y z a d f : Point}

private theorem Two.payer (q : Two A L x) (j : y ∈ triples L)
    (one : (neighborsIn A (triples L) y).card = 1) :
    ∃ d, A.Adj x d ∧ A.Adj y d ∧ 2 ≤ spare A L d ∧
      (spare A L d = 2 → mass A (dual A univ y) = 166) := by
  have p := q.data
  have big : 2 ≤ (L x).card := by have := mem_triple.mp q.mem; omega
  have yx : y ≠ x := by
    intro eq
    rw [eq] at one
    exact q.miss (card_pos.mp (by omega))
  have need := spare_row p.rows p.edge y
  rw [one,mem_triple.mp j] at need
  obtain ⟨d,m,pos⟩ : ∃ d ∈ neighborsIn A univ y, 0 < spare A L d := by
    by_contra! no
    have zero : (∑ v ∈ neighborsIn A univ y, spare A L v) = 0 :=
      sum_eq_zero fun v u => Nat.eq_zero_of_le_zero (no v u)
    omega
  have common (v) (u : v ∈ neighborsIn A univ y) (paid : 0 < spare A L v) :
      v ∈ label A univ x y := by
    have e := (mem_neighbors.mp u).2
    have ne : v ≠ x := fun eq => q.apart j (eq ▸ e.symm)
    exact mem_label.mpr ⟨mem_univ _,(p.exhaust big q.miss).2 v ne paid,e⟩
  have win := common d m pos
  have zero (v) (u : v ∈ (neighborsIn A univ y).erase d) : spare A L v = 0 := by
    by_contra nz
    have k := common v (mem_erase.mp u).2 (Nat.pos_of_ne_zero nz)
    exact (mem_erase.mp u).1 (card_le_one_iff.mp (q.cap j yx) k win)
  have pay : (∑ v ∈ neighborsIn A univ y, spare A L v) = spare A L d := by
    rw [← add_sum_erase _ _ m,sum_eq_zero zero,add_zero]
  refine ⟨d,(mem_label.mp win).2.1,(mem_neighbors.mp m).2,by omega,?_⟩
  intro two
  have account := cut_account p.rows y
  rw [pay,two,p.edge,one,six p big q.miss j] at account
  omega

set_option maxHeartbeats 800000 in
theorem Two.path_pay (q : Two A L x) (c : Center A L a) (size : (block L (L a)).card = 3) :
    ∀ v ∈ twice L, L v ⊆ L a := by
  have p := q.data
  obtain ⟨y,j,z,k,ne,ay,az,l,r⟩ := c.cut_leaves p.rows size
  obtain ⟨d,xd,yd,sd,cut⟩ := q.payer j l
  obtain ⟨f,_,zf,sf,_⟩ := q.payer k r
  have diff : d ≠ f := by
    intro eq
    rw [← eq] at zf
    have big : 2 ≤ (L x).card := by have := mem_triple.mp q.mem; omega
    have apart := p.rows.thin.tf (mem_univ a) (mem_univ y) (mem_univ z) ay az
    have xy : x ≠ y := fun e => q.apart c.mem (e.symm ▸ ay.symm)
    have xz : x ≠ z := fun e => q.apart c.mem (e.symm ▸ az.symm)
    have ad : a ≠ d := fun e => q.apart c.mem (e.symm ▸ xd)
    have common : 1 < (label A univ a d).card := one_lt_card.mpr
      ⟨y,mem_label.mpr ⟨mem_univ _,ay,yd.symm⟩,z,mem_label.mpr ⟨mem_univ _,az,zf.symm⟩,ne⟩
    have two : spare A L d = 2 := by
      by_contra high
      have low : (neighborsIn A univ d).card ≤ 5 := by unfold spare at high sd; omega
      have := LowPairs.common p.rows.thin ad (six p big q.miss c.mem).le low (by decide)
      omega
    have cap := at_most_one p.rows.thin (cut two) (six p big q.miss j)
      (six p big q.miss k) (six p big q.miss q.mem) apart
      (fun e => q.apart j e.symm) (fun e => q.apart k e.symm) ne.symm xy xz
      ⟨d,mem_label.mpr ⟨mem_univ _,yd,xd⟩⟩
    exact ad (card_le_one_iff.mp cap (mem_label.mpr ⟨mem_univ _,ay.symm,az.symm⟩)
      (mem_label.mpr ⟨mem_univ _,yd,zf⟩))
  have fit {u v : Point} (t : u ∈ triples L) (e : A.Adj a u) (hit : A.Adj u v) :
      L v ⊆ L a := by
    have opp := opposite_class p.rows (mem_triple.mp c.mem) (x := a) (mem_cls.mpr rfl)
      (mem_neighbors.mpr ⟨t,e⟩)
    have sub := near_triple p.rows hit
    rw [mem_cls.mp opp,other_other] at sub
    exact sub
  intro v m
  have pos := double_spare p.rows (show (L v).card = 2 from (mem_filter.mp m).2)
  by_cases h : v ∈ ({d,f} : Finset Point)
  · rw [mem_insert,mem_singleton] at h
    rcases h with eq|eq
    · rw [eq]; exact fit j ay yd
    rw [eq]; exact fit k az zf
  have bound := sum_le_sum_of_subset (f := spare A L) (subset_univ (insert v {d,f}))
  rw [sum_insert h,sum_pair diff,p.budget] at bound
  omega

end Erdos151.MarkSums.TripleBlocks.CutMissTriple
