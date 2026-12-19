import MathProofs.TomarPencil.Partners

/-! Derive the local partner quota from incidence, including the multiplicities on K. -/
namespace TomarPencil
open Finset
variable {P L : Type*} [DecidableEq P]

def Board.deficit (B : Board P L) (p : Fin 3) (z : P) := 3 - degree (B.grid p) B.ends z

namespace Pencil
variable {A : Arc P L} (D : Pencil A) {x z : P} {l : L} {p q r : Fin 3}

theorem degree_at_zero (hz : z ∈ D.zeros) (p) :
    degree (D.packet p) A.pts z = degree (D.packet p) D.edge z := by
  simp only [degree,edge,mem_inter,hz,and_true]

theorem degree_bound (hz : z ∈ D.zeros) (p) : degree (D.packet p) A.pts z ≤ 3 := by
  have lim (u) (hu : u ∈ D.group p false) : degree (D.cells z p) A.pts u ≤ 1 := by
    apply card_le_one.mpr
    intro l hl m hm
    simp only [mem_filter,cells] at hl hm
    exact (A.join u (D.group_point hu).1 z (by rintro rfl; exact D.group_nonzero hu hz)).unique
      ⟨(D.mem_packet.mp hl.1.1).1.1,hl.2,hl.1.2⟩ ⟨(D.mem_packet.mp hm.1.1).1.1,hm.2,hm.1.2⟩
  have h := sum_le_sum lim
  have hit (l) (hl : l ∈ D.cells z p) : (A.pts l ∩ D.group p false).card = 1 :=
    D.packet_hits (mem_filter.mp hl).1 _
  rw [count_reverse,sum_congr rfl hit,sum_const,sum_const,D.group_size] at h
  simpa [cells,degree] using h

theorem at_zero (hz : z ∈ D.zeros) (p) :
    degree (D.packet p) A.pts z + D.board.deficit p z = 3 := by
  have h := D.degree_bound hz p
  change _ + (3 - degree (D.packet p) D.edge z) = 3
  rw [← D.degree_at_zero hz]; omega

theorem degree_off (hl : l ∈ D.packet p) (a : p ≠ q) (hx : x ∈ A.block l)
    (he : x ∉ D.edge l) : degree (D.packet q) A.pts x = 0 := by
  have hz : x ∉ D.zeros := fun h => he (mem_inter.mpr ⟨(A.mem_block.mp hx).1,h⟩)
  have g (n) {m} (h : m ∈ D.packet n) (k : x ∈ A.block m) : ∃ b, x ∈ D.group n b := by
    rcases mem_union.mp (D.packet_block h k) with v | v
    · exact (hz (mem_inter.mp v).2).elim
    rcases mem_union.mp v with t | t
    · exact ⟨false,t⟩
    · exact ⟨true,t⟩
  obtain ⟨b,hb⟩ := g _ hl hx
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro m hm
  obtain ⟨k,u⟩ := mem_filter.mp hm
  obtain ⟨_,t⟩ := g _ k (A.mem_block.mpr ⟨u,(A.mem_block.mp hx).2⟩)
  exact a (D.group_unique hb t).1

variable [DecidableEq L]

theorem quota (hl : l ∈ D.packet p) (a : p ≠ q) (b : p ≠ r) (c : q ≠ r) :
    1 ≤ ∑ z ∈ D.edge l, D.board.deficit q z ∧
    (D.partners l p r).card + ∑ z ∈ D.edge l, D.board.deficit q z = 3 := by
  obtain ⟨v,w,ne,e⟩ := card_eq_two.mp (show (D.edge l).card = 2 from (D.mem_packet.mp hl).1.2)
  have hv : v ∈ D.edge l := by rw [e]; simp
  have hw : w ∈ D.edge l := by rw [e]; simp
  obtain ⟨vl,vz⟩ := mem_inter.mp hv
  obtain ⟨wl,wz⟩ := mem_inter.mp hw
  have vk := (D.mem_zeros.mp vz).1
  have wk := (D.mem_zeros.mp wz).1
  have u := endpoint (A := A) (D.mem_packet.mp hl).1.1
    (Q := D.packet q) (fun _ h => (D.mem_packet.mp h).1.1)
    (fun h => a (D.board_valid.index p q l hl h)) (D.packet_size q) vl wl
    (S := D.singles l) (T := D.doubles l r) (J := D.partners l p r)
    (fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1)
    (fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1)
    (D.singles_count hl) (D.doubles_count hl b) (filter_subset _ _)
    (D.at_zero vz q) (D.at_zero wz q) (by
      intro x hx
      by_cases hk : x ∈ A.K
      · have h : x ∉ A.pts l \ A.K := by simp [hk]
        simp only [partners,doubles,singles,mem_filter,h,false_and,ite_false,add_zero]
        by_cases k : v = x
        · subst x; simp [Ne.symm ne]
        by_cases j : w = x
        · subst x; simp [ne]
        have t : x ∉ D.edge l := by simp [e,Ne.symm k,Ne.symm j]
        simp [k,j,D.degree_off hl a (A.mem_block.mpr ⟨hx,hk⟩) t]
      · have k : v ≠ x := by rintro rfl; contradiction
        have j : w ≠ x := by rintro rfl; contradiction
        simp only [k,j,ite_false,zero_add]
        exact D.outside_count hl a b c (mem_sdiff.mpr ⟨hx,hk⟩))
  rw [e,sum_insert (by simp [ne]),sum_singleton,← add_assoc]
  exact ⟨u.1,u.2.2⟩

end Pencil
end TomarPencil
