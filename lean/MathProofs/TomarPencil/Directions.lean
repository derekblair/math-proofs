import MathProofs.TomarPencil.Grids
import MathProofs.TomarPencil.Compatibility
import Mathlib.Data.Finset.Prod

/-! Construct the singleton directions, and the zero triples as an actual
partition, with no choice of vertex numbering. -/
namespace TomarPencil.Pencil
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {A : Arc P L}
variable (D : Pencil A) {x y : P} {l m d : L}

def zeroDirs := (A.pencil D.o).filter fun l => D.inside l = 0
def tripleOn (d : L) := (A.block d).erase D.o
def singleDirs := (A.pencil D.o).filter fun l => D.inside l = 1

omit [DecidableEq L] in
theorem at_centre (hd : d ∈ A.pencil D.o) (he : l ∈ A.pencil D.o)
    (hx : x ∈ D.tripleOn d) (hy : x ∈ D.tripleOn l) : d = l := by
  obtain ⟨hd,ha⟩ := A.mem_pencil.mp hd
  obtain ⟨he,hb⟩ := A.mem_pencil.mp he
  exact (A.join _ D.centre_mem x (mem_erase.mp hx).1.symm).unique
    ⟨hd,ha,(A.mem_block.mp (mem_erase.mp hx).2).1⟩
    ⟨he,hb,(A.mem_block.mp (mem_erase.mp hy).2).1⟩

omit [DecidableEq L] in
theorem triple_size (hd : d ∈ A.pencil D.o) : (D.tripleOn d).card = 3 := by
  obtain ⟨hd,ha⟩ := A.mem_pencil.mp hd
  rw [tripleOn,card_erase_of_mem (A.mem_block.mpr ⟨ha,D.centre_mem⟩),A.block_card hd]

omit [DecidableEq L] in
theorem zero_triple (hd : d ∈ D.zeroDirs) : D.tripleOn d = A.pts d ∩ D.zeros := by
  obtain ⟨hd,hi⟩ := mem_filter.mp hd
  obtain ⟨hs,ho⟩ := A.mem_pencil.mp hd
  ext x
  simp only [tripleOn,mem_erase,Arc.mem_block,mem_inter,D.mem_zeros]
  refine ⟨fun ⟨ne,hx,hk⟩ => ⟨hx,hk,fun i h =>
    D.inside_free hi i (D.radial_closed hs ho hx ne i h)⟩,?_⟩
  exact fun ⟨hx,hk,h⟩ => ⟨fun e => h 0 (e.symm ▸ D.centre 0),hx,hk⟩

omit [DecidableEq L] in
theorem zero_radial (hx : x ∈ D.zeros) (hd : d ∈ A.pencil D.o) (a : x ∈ A.pts d) :
    d ∈ D.zeroDirs := by
  obtain ⟨hk,hn⟩ := D.mem_zeros.mp hx
  apply mem_filter.mpr
  refine ⟨hd,?_⟩
  have h (i) : ¬ A.block d ⊆ D.X i :=
    fun s => hn i (s (A.mem_block.mpr ⟨a,hk⟩))
  simp [inside,h]

omit [DecidableEq L] in
theorem zero_partition (hx : x ∈ D.zeros) :
    ∃! d, d ∈ D.zeroDirs ∧ x ∈ D.tripleOn d := by
  have hn : D.o ≠ x := fun e => (D.mem_zeros.mp hx).2 0 (e ▸ D.centre 0)
  obtain ⟨d,⟨hs,ho,h⟩,_⟩ := A.join _ D.centre_mem x hn
  have hd := A.mem_pencil.mpr ⟨hs,ho⟩
  have ha := D.zero_radial hx hd h
  have hb : x ∈ D.tripleOn d := by rw [D.zero_triple ha]; exact mem_inter.mpr ⟨h,hx⟩
  exact ⟨d,⟨ha,hb⟩,fun l hl => D.at_centre (mem_filter.mp hl.1).1 hd hl.2 hb⟩

omit [DecidableEq L] in
theorem zero_dirs_size : D.zeroDirs.card = 3 := by
  have u := sum_hits D.zeroDirs (fun d => A.pts d) D.zeros 3 (by
    intro x hx
    obtain ⟨d,⟨hd,h⟩,u⟩ := D.zero_partition hx
    rw [D.zero_triple hd] at h
    exact ⟨d,⟨hd,(mem_inter.mp h).1⟩,fun m hm => u m ⟨hm.1,by
      rw [D.zero_triple hm.1]; exact mem_inter.mpr ⟨hm.2,hx⟩⟩⟩)
    (fun d hd => by rw [← D.zero_triple hd,D.triple_size (mem_filter.mp hd).1])
  rw [D.zero_count] at u
  omega

theorem singleton_exists (i : Fin 4) : ∃ d ∈ A.pencil D.o, D.mark d = {i} := by
  let others := (univ : Finset (Fin 4)).erase i
  have h (j : Fin 4) : ∃ l ∈ A.pencil D.o, i ≠ j → D.X i ∩ D.X j = A.block l := by
    by_cases hn : i = j
    · obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (A.pencil D.o).card by
        rw [A.pencil_in D.centre_mem]; decide)
      exact ⟨m,hm,fun he => (he hn).elim⟩
    obtain ⟨l,hl,t⟩ := D.shared i j hn
    exact ⟨l,hl,fun _ => t⟩
  choose f hf using h
  have cnt : (others.image f).card ≤ 3 := by
    refine le_trans card_image_le ?_
    simp [others]
  have k := Arc.inside_at (D.plane i) (D.centre i)
  obtain ⟨d,hd,hn⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt cnt
    (show 3 < ((A.pencil D.o).filter fun l => A.block l ⊆ D.X i).card by omega))
  obtain ⟨hd,hi⟩ := mem_filter.mp hd
  refine ⟨d,hd,?_⟩
  ext j
  rw [D.mem_mark,mem_singleton]
  refine ⟨fun hj => ?_,by rintro rfl; exact hi⟩
  by_contra hne
  have e := (hf j).2 (Ne.symm hne)
  have he : A.block d ⊆ A.block (f j) := by rw [← e]; exact subset_inter hi hj
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (D.tripleOn d).card by rw [D.triple_size hd]; decide)
  have eq := D.at_centre (hf j).1 hd (x := x)
    (mem_erase.mpr ⟨(mem_erase.mp hx).1,he (mem_erase.mp hx).2⟩) hx
  exact hn (mem_image.mpr ⟨j,mem_erase.mpr ⟨hne,mem_univ _⟩,eq⟩)

omit [DecidableEq L] in
theorem single_radial {i : Fin 4} (hd : d ∈ A.pencil D.o) (h : D.mark d = {i}) :
    D.Radial d := ⟨hd,by rw [← D.mark_size,h,card_singleton]⟩

end TomarPencil.Pencil
