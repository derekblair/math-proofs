import MathProofs.Erdos151.RamseyDouble96
import MathProofs.Erdos151.RamseyEndpointDegrees

/-! Four sixes in the second cut need at least twenty contacts.
The shared six adds four more, but only twenty-two are available. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.FiveSix96
open Frozen WalkDeficit TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

set_option maxHeartbeats 1000000 in
theorem exclude (h : Thin A univ 8) (m : mass A univ = 260)
    (low : ∀ x, 2 ≤ ∑ v ∈ neighborsIn A univ x, loss A v) : (sixes A).card ≠ 5 := by
  intro five
  obtain ⟨y,z,p⟩ := pair h m low five
  obtain ⟨a,ha,ca⟩ := p.center
  obtain ⟨_,ya,za⟩ := mem_label.mp ca
  let H := dual A (dual A univ y) z
  obtain ⟨n,small⟩ := p.cut ha ca
  have cap : Thin A H 6 := (h.away (mem_univ y)).away p.apart
  have each (v) (i : v ∈ (sixes A).erase a) : 5 ≤ (neighborsIn A H v).card := by
    obtain ⟨ne,j⟩ := mem_erase.mp i
    have := mem_sixes.mp j
    have := mem_sevens.mp p.left
    have := mem_sevens.mp p.right
    have vy : v ≠ y := by rintro rfl; omega
    have vz : v ≠ z := by rintro rfl; omega
    exact min22 cap n small v (mem_dual.mpr ⟨mem_dual.mpr ⟨mem_univ _,vy,
      p.unique ha j ne y ya⟩,vz,p.unique ha j ne z za⟩)
  have sub : neighborsIn A univ a ⊆ insert y (insert z (neighborsIn A H a)) := by
    intro v i
    obtain ⟨u,e⟩ := mem_neighbors.mp i
    by_cases vy : v = y
    · exact mem_insert.mpr (.inl vy)
    by_cases vz : v = z
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl vz)))
    have j : v ∈ H := mem_dual.mpr ⟨mem_dual.mpr ⟨u,vy,
      fun f => h.tf (mem_univ _) (mem_univ _) u ya f e⟩,vz,
      fun f => h.tf (mem_univ _) (mem_univ _) u za f e⟩
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_neighbors.mpr ⟨j,e⟩))))
  have used := (card_le_card sub).trans (card_insert_le _ _)
  rw [mem_sixes.mp ha] at used
  have := card_insert_le z (neighborsIn A H a)
  have lower := sum_le_sum each
  rw [sum_const,smul_eq_mul,card_erase_of_mem ha,five] at lower
  have upper := sum_le_sum (s := H) fun v _ =>
    (show (neighborsIn A (sixes A) v).card ≤ 1 by have := p.one v; omega)
  change H.card = 22 at n
  rw [sum_const,smul_eq_mul,n,incidence_flip,← add_sum_erase _ _ ha] at upper
  omega

theorem saturated (h : Rows A L) (m : mass A univ = 260)
    (low : ∀ x, 2 ≤ ∑ v ∈ neighborsIn A univ x, loss A v)
    (tight : (∑ x, (L x).card) + (blank L).card = 46) :
    (∑ x, (L x).card) + 2*(blank L).card + (once L).card ≠ 73 := by
  intro eq
  have few := capped130 h.thin m low
  have many := excess130 h
  have floor (v : Point) : 6 ≤ (neighborsIn A univ v).card := by
    by_contra! small
    have i : v ∈ fiveSet95 A := mem_filter.mpr ⟨mem_univ _,by have := min_five h.thin v; omega⟩
    have := card_pos.mpr (show (fiveSet95 A).Nonempty from ⟨v,i⟩)
    omega
  have all := (degree_budget (e := 130) h m).2.2 (by omega)
  have each (x : Point) (_ : x ∈ univ) :
      (L x).card + 2*zeroWt (L x).card + (if x ∈ once L then 1 else 0) =
      2 + (if (neighborsIn A univ x).card = 6 then 1 else 0) := by
    have := floor x
    have total : (neighborsIn A univ x).card + max 1 (L x).card = 9 := all x
    simp only [mem_once,zeroWt]
    split_ifs <;> omega
  have total := sum_congr rfl each
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,filter_mem_eq_inter,
    univ_inter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  apply exclude h.thin m low
  unfold sixes
  omega

end Erdos151.MarkSums.FiveSix96
