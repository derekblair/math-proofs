import MathProofs.TomarPencil.Transversals

/-! Count all the spreads and the transversal blocks they use. -/
namespace TomarPencil
open Finset
variable {P L : Type*} [DecidableEq P] {A : Arc P L} {x : P}

namespace Arc
variable (A)

def outside := (A.sec.biUnion A.pts) \ A.K

theorem outside_iff : x ∈ A.outside ↔ x ∉ A.K := by
  refine ⟨fun h => (mem_sdiff.mp h).2,fun h => mem_sdiff.mpr ⟨?_,h⟩⟩
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (A.pencil x).card by rw [A.pencil_out h]; decide)
  exact mem_biUnion.mpr ⟨l,A.mem_pencil.mp hl⟩

theorem sec_size : A.sec.card = 130 := by
  have t := count_reverse A.sec A.pts A.K
  have h (x) (hx : x ∈ A.K) : degree A.sec A.pts x = 13 := A.pencil_in hx
  rw [sum_congr rfl h,sum_congr rfl A.four,sum_const,sum_const,A.size] at t
  simp at t
  omega

theorem outside_size : A.outside.card = 117 := by
  have t := count_reverse A.sec A.pts A.outside
  have h (x) (hx : x ∈ A.outside) : degree A.sec A.pts x = 10 :=
    A.pencil_out (A.outside_iff.mp hx)
  have k (l) (hl : l ∈ A.sec) : (A.pts l ∩ A.outside).card = 9 := by
    rw [show A.pts l ∩ A.outside = A.pts l \ A.K by
      ext y; rw [mem_inter,A.outside_iff,mem_sdiff]]
    exact outside_count hl
  rw [sum_congr rfl h,sum_congr rfl k,sum_const,sum_const,A.sec_size] at t
  simp at t
  omega

end Arc

namespace Axis
variable (F : Axis A) {l : L} [DecidableEq L]

theorem six (hx : x ∈ A.outside) (hn : x ∉ F.extra) :
    (A.pencil x ∩ F.trans).card = 6 := by
  have hk := A.outside_iff.mp hx
  have no : x ∉ A.pts F.line := fun a => hn (mem_sdiff.mpr ⟨a,hk⟩)
  have single (l) (hl : l ∈ A.pencil x \ F.trans) :
      (A.pts l ∩ A.block F.line).card = 1 := by
    obtain ⟨hs,ns⟩ := mem_sdiff.mp hl
    obtain ⟨hs,a⟩ := A.mem_pencil.mp hs
    have ne : l ≠ F.line := by rintro rfl; contradiction
    have d : ¬ Disjoint (A.block l) (A.block F.line) :=
      fun h => ns (mem_filter.mpr ⟨hs,h⟩)
    obtain ⟨z,u,v⟩ := not_disjoint_iff.mp d
    apply unique_card
    refine ⟨z,mem_inter.mpr ⟨(A.mem_block.mp u).1,v⟩,?_⟩
    intro y hy
    obtain ⟨b,k⟩ := mem_inter.mp hy
    exact (A.meet l hs _ F.sec ne).unique ⟨b,(A.mem_block.mp k).1⟩
      ⟨(A.mem_block.mp u).1,(A.mem_block.mp v).1⟩
  have hit (z) (hz : z ∈ A.block F.line) :
      ∃! l, l ∈ A.pencil x \ F.trans ∧ z ∈ A.pts l := by
    have k := (A.mem_block.mp hz).2
    obtain ⟨l,⟨hl,a⟩,u⟩ := A.pencil_hit (p := x) k (by rintro rfl; contradiction)
    exact ⟨l,⟨mem_sdiff.mpr ⟨hl,fun h => disjoint_left.mp (mem_filter.mp h).2
      (A.mem_block.mpr ⟨a,k⟩) hz⟩,a⟩,fun _ h => u _ ⟨(mem_sdiff.mp h.1).1,h.2⟩⟩
  have k := sum_hits _ A.pts _ 1 hit single
  have w := card_sdiff_add_card_inter (A.pencil x) F.trans
  rw [A.pencil_out hk] at w
  rw [A.block_card F.sec] at k
  omega

end Axis
end TomarPencil
