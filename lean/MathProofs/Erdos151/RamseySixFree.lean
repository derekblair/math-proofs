import MathProofs.Erdos151.RamseySixEdges

/-! Three blanks with room cannot accommodate the missed groups.
At mass eight, every group with four contacts misses the same two
blanks. A group with five contacts must miss at least one of them. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

theorem high_miss (p : SixBudget A L) (few : (high A L).card ≤ 2)
    {a : Fin 6} (j : a ∈ smallMarks L) (c : cost A L a ≤ 4)
    {z : Point} (m : z ∈ high A L) : (neighborsIn A (group L a) z).card = 0 := by
  obtain ⟨x,i,y,k,e,h,g,b,d⟩ := four_misses p j c
  have u : x ∈ high A L := mem_filter.mpr ⟨(mem_filter.mp i).1,h⟩
  have v : y ∈ high A L := mem_filter.mpr ⟨(mem_filter.mp k).1,g⟩
  have eq := eq_of_subset_of_card_le (pair_inside u v)
    (by rw [card_pair_eq_two_iff.mpr e.ne]; exact few)
  rw [← eq,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl
  · exact b
  exact d

theorem Crowded.eight (p : Crowded A L) (eq : mass A (blank L) = 8)
    (budget : (∑ i ∈ smallMarks L, cost A L i) +
      (freeBlanks A L).card + (missesAll A L).card ≤ 16) : False := by
  have many := p.many
  have size := three_small p.toSixBudget
  have few : (high A L).card ≤ 2 := by have := high_bound p.toSixBudget (by omega); omega
  have line (i) (j : i ∈ smallMarks L) : 4 ≤ cost A L i := by
    have := p.line i
    rw [(mem_filter.mp j).2] at this
    unfold cost
    omega
  obtain ⟨a,j,c⟩ : ∃ a ∈ smallMarks L, cost A L a ≤ 4 := by
    by_contra! no
    have t := sum_le_sum (s := smallMarks L) fun i m => (show 5 ≤ cost A L i from no i m)
    rw [sum_const,smul_eq_mul,size] at t
    omega
  obtain ⟨x,i,y,k,e,h,g,_⟩ := four_misses p.toSixBudget j c
  have u : x ∈ high A L := mem_filter.mpr ⟨(mem_filter.mp i).1,h⟩
  have v : y ∈ high A L := mem_filter.mpr ⟨(mem_filter.mp k).1,g⟩
  by_cases all : ∀ b ∈ smallMarks L, cost A L b ≤ 4
  · have sub : high A L ⊆ missesAll A L := fun z m => mem_filter.mpr
      ⟨(mem_filter.mp m).1,fun b n => high_miss p.toSixBudget few n (all b n) m⟩
    have := one_lt_card.mpr ⟨x,sub u,y,sub v,e.ne⟩
    have t := sum_le_sum line
    rw [sum_const,smul_eq_mul,size] at t
    omega
  push Not at all
  obtain ⟨b,n,more⟩ := all
  rw [← add_sum_erase _ _ n] at budget
  have rest (d) (r : d ∈ (smallMarks L).erase b) : 4 ≤ cost A L d :=
    line d (mem_erase.mp r).2
  have t := sum_le_sum rest
  rw [sum_const,smul_eq_mul,card_erase_of_mem n,size] at t
  obtain ⟨z,m,zero,hz⟩ := five_miss p.toSixBudget n (by omega)
  have impossible (s) (l : s ∈ high A L) (miss : (neighborsIn A (group L b) s).card = 0) :
      False := by
    suffices s ∈ missesAll A L by have := card_pos.mpr ⟨s,this⟩; omega
    refine mem_filter.mpr ⟨(mem_filter.mp l).1,?_⟩
    intro d r
    by_cases same : d = b
    · rwa [same]
    apply high_miss p.toSixBudget few r _ l
    by_contra! large
    have strict := sum_lt_sum rest ⟨d,mem_erase.mpr ⟨same,r⟩,large⟩
    rw [sum_const,smul_eq_mul,card_erase_of_mem n,size] at strict
    omega
  rcases hz with r|⟨w,f,adj,miss⟩
  · exact impossible z (mem_filter.mpr ⟨(mem_filter.mp m).1,r⟩) zero
  rcases overlap (by omega) i k e.ne m f adj.ne with rfl|rfl|rfl|rfl
  · exact impossible _ u zero
  · exact impossible _ v zero
  · exact impossible _ u miss
  exact impossible _ v miss

theorem free_limit (p : SixBudget A L) : (freeBlanks A L).card ≤ 2 := by
  by_contra! many
  have q : Crowded A L := ⟨p,many⟩
  rcases q.bounds with ⟨eq,few,no,all⟩|⟨eq,cap⟩
  · obtain ⟨a,j⟩ := card_pos.mp (show 0 < (smallMarks L).card by rw [three_small p]; decide)
    obtain ⟨x,i,_,hx⟩ := five_miss p j (all a j).le
    rcases hx with h|⟨y,k,e,_⟩
    · have := card_pos.mpr (show (high A L).Nonempty from
        ⟨x,mem_filter.mpr ⟨(mem_filter.mp i).1,h⟩⟩)
      have := high_bound p (by omega)
      omega
    have m : x ∈ missesAll A L := mem_filter.mpr ⟨(mem_filter.mp i).1,
      fun b n => matching_miss p eq few.le i k e n (all b n).le⟩
    have := card_pos.mpr ⟨x,m⟩
    omega
  exact q.eight eq cap

end Erdos151.MarkSums.SixBlanks
