import MathProofs.Erdos151.RamseySix41Split
import MathProofs.Erdos151.RamseySix41Quiet
import MathProofs.Erdos151.RamseySix41Path

/-! Six blanks and twenty-one private vertices leave no double.
This uses neither an incidence count nor a residual edge count. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6}
  {x f y l u v z d : Point}

namespace PairCut

theorem Data.closed (p : Data A L a b d) (none : ¬ (freeBlanks A L).Nonempty) : False := by
  have six := all_closed p.toSixBudget none
  have no : Silent A L d := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨w,i⟩ := card_pos.mp pos
    obtain ⟨m,e⟩ := mem_neighbors.mp i
    exact none ⟨w,positive_free p.toSixBudget m (y := d)
      (by rw [p.lab,card_pair_eq_two_iff.mpr p.diff]) e.symm⟩
  obtain ⟨ga,gb,_⟩ := p.miss p.diff p.lab no
  have unit (c : Fin 6) (small : (group L c).card = 3) (w) (m : w ∈ blank L) :
      hits A L w c = 1 := by
    have line (t) (_ : t ∈ smallMarks L) : 6 ≤ cost A L t := by
      have each (z) (i : z ∈ blank L) : 1 ≤ hits A L z t := by
        by_contra! zero
        exact none ⟨z,missing_free p.toSixBudget i (a := t) (by omega)⟩
      have total := sum_le_sum each
      rw [sum_const,smul_eq_mul,p.six,mul_one] at total
      exact total
    have each (z) (i : z ∈ blank L) : 1 ≤ hits A L z c := by
      by_contra! zero
      exact none ⟨z,missing_free p.toSixBudget i (a := c) (by omega)⟩
    by_contra ne
    have t := sum_lt_sum each ⟨w,m,lt_of_le_of_ne (each w m) ne.symm⟩
    rw [sum_const,smul_eq_mul,p.six,mul_one] at t
    change 6 < cost A L c at t
    have high := sum_lt_sum line ⟨c,mem_filter.mpr ⟨mem_univ _,small⟩,t⟩
    rw [sum_const,smul_eq_mul,three_small p.toSixBudget] at high
    have := small_cost p.toSixBudget
    have := places p.toSixBudget
    omega
  obtain ⟨x,f,y,l,u,v,r⟩ := low_frame p.toSixBudget six
  exact p.all_unit no (fun w m => ⟨unit a ga w m,unit b gb w m⟩) six r

theorem Data.path (p : Data A L a b d) (h : Priced A L)
    (r : Frame A L x f y l u v) (e : A.Adj x y)
    (i : x ∈ freeBlanks A L) (j : y ∈ freeBlanks A L) : False := by
  have no : Silent A L d := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨w,m⟩ := card_pos.mp pos
    obtain ⟨k,edge⟩ := mem_neighbors.mp m
    have hit := positive_free p.toSixBudget k (y := d)
      (by rw [p.lab,card_pair_eq_two_iff.mpr p.diff]) edge.symm
    have pair := eq_of_subset_of_card_le (pair_inside i j)
      (by rw [card_pair_eq_two_iff.mpr e.ne]; exact free_limit p.toSixBudget)
    rw [← pair,mem_insert,mem_singleton] at hit
    rcases hit with rfl|rfl
    · exact p.live h r e edge
    exact p.live h r.reverse e.symm edge
  have t := r.turn.triple p.toSixBudget
  rcases p.crossing h r e (fun _ k => p.no_edge no (t.sub k)) with s|s|s|s
  · exact p.quiet_share h r e no s
  · exact p.quiet_share h r.reverse e.symm no s
  · exact p.swap.quiet_share h r e no s
  exact p.swap.quiet_share h r.reverse e.symm no s

end PairCut

theorem excludeDouble (p : SixBudget A L) (m : z ∈ twice L) : False := by
  obtain ⟨a,b,ne,lab⟩ := card_eq_two.mp (mem_filter.mp m).2
  have h : PairCut.Data A L a b z := ⟨p,ne,lab⟩
  by_cases free : (freeBlanks A L).Nonempty
  · obtain ⟨x,i,y,j,e,six|⟨q,dx,dy⟩⟩ := PairCut.limit p free
    · exact h.low_impossible six i j e
    obtain ⟨f,l,u,v,r⟩ := PairCut.high_frame p q (mem_filter.mp i).1 (mem_filter.mp j).1 e dx dy
    exact h.path (PairCut.price p q i j e dx dy) r e i j
  exact h.closed free

end Erdos151.MarkSums.SixBlanks
