import MathProofs.TomarPencil.Packets

/-! The two complementary groups give genuine grid coordinates. -/
namespace TomarPencil.Pencil
open Finset
variable {P L : Type*} [DecidableEq P] {A : Arc P L}
variable (D : Pencil A) {x y : P} {l m : L} {p q : Fin 3} {b : Bool}

theorem opposite_ne (hx : x ∈ D.group p b) (hy : y ∈ D.group p (!b)) : x ≠ y := by
  rintro rfl
  have h := (D.group_unique hx hy).2
  cases b <;> contradiction

theorem opposite_labels (hx : x ∈ D.group p b) (hy : y ∈ D.group p (!b)) :
    D.label y = (D.label x)ᶜ := by
  rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2,side_flip]

theorem through_cell (hx : x ∈ D.group p b) (hy : y ∈ D.group p (!b))
    (hl : l ∈ A.sec) (a : x ∈ A.pts l) (c : y ∈ A.pts l) :
    l ∈ D.packet p := by
  have opp := D.opposite_labels hx hy
  have h1 := D.occupied hx a
  have h2 := D.occupied hy c
  have hi : D.inside l = 0 := by
    have n (i : Fin 4) : ¬ A.block l ⊆ D.X i := by
      intro h
      have k := D.mem_label.mpr (h (mem_sdiff.mp h2).1)
      rw [opp,mem_compl] at k
      exact k (D.mem_label.mpr (h (mem_sdiff.mp h1).1))
    simp [inside,n]
  have eq : A.block l \ D.zeros = {x,y} := by
    refine Subset.antisymm ?_ (insert_subset h1 (singleton_subset_iff.mpr h2))
    intro z hz
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hz
    obtain ⟨ha,hk⟩ := A.mem_block.mp hm
    obtain ⟨i,u⟩ : ∃ i, z ∈ D.X i := by
      by_contra! h
      exact hn (D.mem_zeros.mpr ⟨hk,h⟩)
    rw [mem_insert,mem_singleton]
    by_cases h : i ∈ D.label x
    · exact Or.inl ((D.trace_unique hl hi i).unique ⟨ha,u⟩ ⟨a,D.mem_label.mp h⟩)
    · have v : i ∈ D.label y := by rw [opp,mem_compl]; exact h
      exact Or.inr ((D.trace_unique hl hi i).unique ⟨ha,u⟩ ⟨c,D.mem_label.mp v⟩)
  have h := D.nonzero_count hl
  simp [eq,D.opposite_ne hx hy] at h
  have two : D.Two l := ⟨hl,by omega⟩
  exact (D.packet_iff two b).mpr ⟨x,mem_inter.mpr ⟨a,hx⟩⟩

theorem grid_cell (hx : x ∈ D.group p b) (hy : y ∈ D.group p (!b)) :
    ∃! l, l ∈ D.packet p ∧ x ∈ A.pts l ∧ y ∈ A.pts l := by
  obtain ⟨l,⟨hl,a,c⟩,u⟩ := A.join x (D.group_point hx).1 y (D.opposite_ne hx hy)
  exact ⟨l,⟨D.through_cell hx hy hl a c,a,c⟩,
    fun m h => u m ⟨(D.mem_packet.mp h.1).1.1,h.2⟩⟩

theorem grid_stripe (hx : x ∈ D.group p b) :
    ((D.packet p).filter fun l => x ∈ A.pts l).card = 3 := by
  have k := sum_hits ((D.packet p).filter fun l => x ∈ A.pts l) A.pts
    (D.group p (!b)) 1 (by
      intro y hy
      simpa only [mem_filter,and_assoc] using D.grid_cell hx hy)
    (fun l hl => D.packet_hits (mem_filter.mp hl).1 (!b))
  rwa [mul_one,D.group_size] at k

theorem packet_size (p) : (D.packet p).card = 9 := by
  calc
    _ = ∑ l ∈ D.packet p, (A.pts l ∩ D.group p false).card := by
      simp [sum_congr (s₁ := D.packet p) rfl (fun l hl => D.packet_hits hl false)]
    _ = ∑ x ∈ D.group p false, ((D.packet p).filter fun l => x ∈ A.pts l).card := by
      simp_rw [inter_comm _ (D.group p false), ← filter_mem_eq_inter, card_filter]
      rw [sum_comm]
    _ = 9 := by
      rw [sum_congr rfl (fun x h => D.grid_stripe h),sum_const,D.group_size]
      decide

theorem stripe_disjoint (hx : x ∈ D.group p b) (hl : l ∈ A.pencil x)
    (hm : m ∈ A.pencil x) (ne : l ≠ m) : Disjoint (D.edge l) (D.edge m) := by
  obtain ⟨hs,a⟩ := A.mem_pencil.mp hl
  obtain ⟨ht,c⟩ := A.mem_pencil.mp hm
  rw [disjoint_left]
  intro y ha hc
  have eq := (A.meet l hs m ht ne).unique
    ⟨(mem_inter.mp ha).1,(mem_inter.mp hc).1⟩ ⟨a,c⟩
  exact D.group_nonzero hx (eq ▸ (mem_inter.mp ha).2)

theorem zero_join (hx : x ∈ D.zeros) (hy : y ∈ D.zeros) (ne : x ≠ y)
    (hl : l ∈ A.sec) (a : x ∈ A.pts l) (c : y ∈ A.pts l) (ho : D.o ∉ A.pts l) :
    D.Two l := by
  have k : 2 ≤ D.z l := by
    have s : {x,y} ⊆ A.pts l ∩ D.zeros :=
      insert_subset (mem_inter.mpr ⟨a,hx⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨c,hy⟩))
    simpa [z,ne] using card_le_card s
  have t := D.off_weight hl ho
  exact ⟨hl,by omega⟩

end TomarPencil.Pencil
