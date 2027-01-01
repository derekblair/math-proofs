import MathProofs.Erdos151.RamseySix41Full
import MathProofs.Erdos151.RamseySix41Small

/-! At the separate edge, the two private groups of a double
must supply a common neighbor with an end leaf of the path.
A full group cannot be required for that role. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks.PairCut
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6}
  {x y z u v w d f l : Point}

structure Shared (A : SimpleGraph Point) (L : Point → Label)
    (a : Fin 6) (f u : Point) : Prop where
  small : (group L a).card = 3
  touch : ∃ w ∈ group L a, A.Adj f w ∧ A.Adj u w

theorem Priced.other (h : Priced A L) (ga : (group L a).card = 3)
    (t : Three A L f y u) (m : w ∈ group L a) (i : A.Adj f w) (j : A.Adj u w) :
    1 ≤ hits A L y a ∧ ¬ A.Adj y w := by
  have need (sub : neighborsIn A (group L a) y ⊆ {w}) : False := by
    apply t.two h.toSixBudget m
    intro r k z n
    have le := h.unit (t.sub k) ga
    simp only [mem_insert,mem_singleton] at k
    rcases k with rfl|rfl|rfl
    · exact mem_singleton.mpr (card_le_one_iff.mp le n (mem_neighbors.mpr ⟨m,i⟩))
    · exact sub n
    exact mem_singleton.mpr (card_le_one_iff.mp le n (mem_neighbors.mpr ⟨m,j⟩))
  constructor
  · unfold hits
    by_contra! zero
    apply need
    rw [card_eq_zero.mp (show (neighborsIn A (group L a) y).card = 0 by omega)]
    exact empty_subset _
  intro e
  have le := h.unit (a := a) (t.sub (show y ∈ ({f,y,u} : Finset Point) by simp)) ga
  exact need (fun _ k => mem_singleton.mpr (card_le_one_iff.mp le k (mem_neighbors.mpr ⟨m,e⟩)))

theorem Shared.force (s : Shared A L a f u) (h : Priced A L)
    (r : Frame A L x f y l u v) : 1 ≤ hits A L y a := by
  obtain ⟨w,m,i,j⟩ := s.touch
  exact (h.other s.small (r.cross h.toSixBudget (.inl rfl)) m i j).1

theorem Shared.unique (s : Shared A L a f u) (h : Priced A L)
    (r : Frame A L x f y l u v) (t : Shared A L a f v) : False := by
  obtain ⟨w,m,i,j⟩ := s.touch
  obtain ⟨z,n,k,e⟩ := t.touch
  have le := h.unit (a := a) (z := f) (by rw [r.eq]; simp) s.small
  have same := card_le_one_iff.mp le (mem_neighbors.mpr ⟨m,i⟩) (mem_neighbors.mpr ⟨n,k⟩)
  rw [same] at j
  exact h.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) r.uv j e

private theorem avoid (h : Priced A L) (r : Frame A L x f y l u v) (e : A.Adj x y)
    (first : ¬ Shared A L a f u) (second : ¬ Shared A L a l u) :
    ∃ w ∈ group L a, A.Adj u w ∧ ¬ A.Adj f w ∧ ¬ A.Adj l w := by
  by_cases big : (group L a).card = 4
  · exact full_avoid h.toSixBudget big (h.tariff.1 _ big) r e
  have small : (group L a).card = 3 := by have := h.low a; have := h.private_cap a; omega
  have one := h.leaf_hit (z := u) (by rw [r.eq]; simp) (r.leaf u (by simp)) small
  obtain ⟨w,m⟩ := card_pos.mp (show 0 < (neighborsIn A (group L a) u).card from one.ge)
  obtain ⟨i,j⟩ := mem_neighbors.mp m
  exact ⟨w,i,j,fun k => first ⟨small,w,i,k,j⟩,fun k => second ⟨small,w,i,k,j⟩⟩

theorem Data.crossing (p : Data A L a b d) (h : Priced A L)
    (r : Frame A L x f y l u v) (e : A.Adj x y)
    (no : ∀ z ∈ ({f,l,v} : Finset Point), ¬ A.Adj d z) :
    Shared A L a f u ∨ Shared A L a l u ∨ Shared A L b f u ∨ Shared A L b l u := by
  by_contra! bad
  obtain ⟨s,i,g,sf,sl⟩ := avoid h r e bad.1 bad.2.1
  obtain ⟨t,j,k,tf,tl⟩ := avoid h r e bad.2.2.1 bad.2.2.2
  have sv := p.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) r.uv g
  have tv := p.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) r.uv k
  have := p.meet (r.turn.triple p.toSixBudget) no i j g k
  tauto

end Erdos151.MarkSums.SixBlanks.PairCut
