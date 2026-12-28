import MathProofs.Erdos151.RamseyLeafSix

/-! Count repeated contacts with the sevens across three independent
sets. The two endpoints cannot both meet the extra six. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point}

variable {b c : Point}

theorem three_unions (p : Five A L) (t : Chain A L x b c y z) :
    (seen A x c z).card + (seen A b y z).card + (seen A x y z).card ≤
      (sevens A).card + (hitsR A x).card + (hitsR A y).card + 2*(hitsR A z).card := by
  have cap := card_le_card (union_subset (seen_sub A x c z) (seen_sub A b y z))
  have sub : seen A x c z ∩ seen A b y z ⊆ hitsR A z ∪ (hitsR A x ∩ hitsR A y) := by
    intro w i
    obtain ⟨l,r⟩ := mem_inter.mp i
    by_cases m : w ∈ hitsR A z
    · exact mem_union_left _ m
    have u := (mem_union.mp l).resolve_right m
    have v := (mem_union.mp r).resolve_right m
    have no {a d} (e : A.Adj a d) (ha : w ∈ hitsR A a) (hd : w ∈ hitsR A d) : False :=
      disjoint_left.mp (apart_neighbors p.rows.thin e _) ha hd
    have hy := (mem_union.mp v).resolve_left (fun j =>
      (mem_union.mp u).elim (fun h => no t.xb h j) (no t.bc j))
    exact mem_union_right _ (mem_inter.mpr ⟨(mem_union.mp u).resolve_right
      (fun h => no t.cy h hy),hy⟩)
  have := card_union_add_card_inter (seen A x c z) (seen A b y z)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_add_card_inter (hitsR A x) (hitsR A y)
  have last : (seen A x y z).card ≤ (hitsR A x ∪ hitsR A y).card + (hitsR A z).card :=
    card_union_le _ _
  omega

set_option maxHeartbeats 800000 in
theorem end_bound (p : Five A L) (t : Chain A L x b c y z) :
    ns A x + ns A y + 2*ns A z ≤ 5 := by
  have q := (p.need_six t).1
  have := p.nine t
  have := p.three_unions t
  have := (p.reach (p.sub t.tx) (p.sub t.tc) (p.sub t.tz) t.xc t.xz t.cz).2
  have := (p.reach (p.sub t.tb) (p.sub t.ty) (p.sub t.tz) t.byEnd t.bz t.yz).2
  have := (p.reach (p.sub t.tx) (p.sub t.ty) (p.sub t.tz) t.xy t.xz t.yz).2
  have per {v} (i : v ∈ triples L) : 2*ns A v + (hitsR A v).card = 6 :=
    q.at_six (p.sub i)
  have := per t.tx
  have := per t.tb
  have := per t.tc
  have := per t.ty
  have := per t.tz
  have := q.six
  have := q.seven
  omega

theorem chain_degrees (p : Five A L) (t : Chain A L x b c y z) :
    ns A x = 1 ∧ ns A b = 3 ∧ ns A c = 2 ∧ ns A y = 2 ∧ ns A z = 1 := by
  obtain ⟨q,need⟩ := p.need_six t
  have := p.end_bound t
  have := p.nine t
  have := t.order
  have := q.six
  have a := p.extra_edge t.xb
  have d := p.extra_edge t.cy
  have e := p.extra_edge t.bc
  have h := p.extra_one y
  have l := p.extra_one z
  have m := p.extra_one c
  rw [t.dx,t.db] at a
  rw [t.dc,t.dy] at d
  rw [t.db,t.dc] at e
  rw [t.dy] at h
  rw [t.dz] at l
  rw [t.dc] at m
  omega

end Erdos151.MarkSums.WalkDeficit.Five
