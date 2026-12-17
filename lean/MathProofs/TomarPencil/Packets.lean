import MathProofs.TomarPencil.Labels

/-! Construct the two-zero packet partition without selecting a representative of
any permutation orbit. A cell is identified by its actual pair of double points. -/
namespace TomarPencil.Pencil
open Finset
variable {P L : Type*} [DecidableEq P] {A : Arc P L}
variable (D : Pencil A) {x y : P} {l : L} {p q : Fin 3} {b : Bool}

def Two (l : L) := l ∈ A.sec ∧ D.z l = 2
def touches (l : L) (p : Fin 3) (b : Bool) := (A.pts l ∩ D.group p b).Nonempty
instance (l : L) (p : Fin 3) (b : Bool) : Decidable (D.touches l p b) := by
  unfold touches
  infer_instance

def packet (p : Fin 3) := A.sec.filter fun l => D.z l = 2 ∧ D.touches l p false

theorem mem_packet : l ∈ D.packet p ↔ D.Two l ∧ D.touches l p false := by
  simp only [packet, Two, mem_filter,and_assoc]

theorem group_point (h : x ∈ D.group p b) : x ∈ A.K ∧ x ≠ D.o :=
  ⟨(mem_erase.mp (mem_filter.mp h).1).2,(mem_erase.mp (mem_filter.mp h).1).1⟩

theorem occupied (hx : x ∈ D.group p b) (hl : x ∈ A.pts l) :
    x ∈ A.block l \ D.zeros :=
  mem_sdiff.mpr ⟨A.mem_block.mpr ⟨hl,(D.group_point hx).1⟩,D.group_nonzero hx⟩

theorem double_at (h : D.Two l) (hx : x ∈ A.block l \ D.zeros) :
    (D.label x).card = 2 := by
  obtain ⟨hl,hz⟩ := h
  obtain ⟨hi,ho⟩ := D.exterior_of_edge hl (Or.inr hz)
  obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
  obtain ⟨hm,hk⟩ := A.mem_block.mp ha
  have u := D.depth_le (show x ≠ D.o by rintro rfl; contradiction)
  have v : D.depth x ≠ 0 := fun e => hn ((D.depth_zero hk).mp e)
  have w : D.depth x ≠ 1 := by
    intro hs
    have := D.singleton_saturated hk hs (A.mem_pencil.mpr ⟨hl,hm⟩) hi
    omega
  rw [D.label_size]
  omega

theorem two_shape (h : D.Two l) :
    ∃ p x y, x ∈ D.group p false ∧ y ∈ D.group p true ∧
      (A.block l \ D.zeros) = {x,y} := by
  obtain ⟨hi,ho⟩ := D.exterior_of_edge h.1 (Or.inr h.2)
  have k : (A.block l \ D.zeros).card = 2 := by
    have := D.nonzero_count h.1
    rw [h.2] at this
    omega
  obtain ⟨x,⟨hxl,hx⟩,_⟩ := D.trace_unique h.1 hi 0
  have hk := (D.plane 0).sub hx
  have hx' : x ∈ A.block l \ D.zeros :=
    mem_sdiff.mpr ⟨A.mem_block.mpr ⟨hxl,hk⟩,fun hz => (D.mem_zeros.mp hz).2 0 hx⟩
  obtain ⟨y,hy,ne⟩ := exists_mem_ne (show 1 < (A.block l \ D.zeros).card by omega) x
  have hy' := A.mem_block.mp (mem_sdiff.mp hy).1
  have dis := D.exterior_double h.1 hi hy'.1 hxl ne
  have eq : D.label y = (D.label x)ᶜ := by
    apply eq_of_subset_of_card_le
    · intro i h
      exact mem_compl.mpr (disjoint_left.mp dis h)
    · rw [card_compl,D.double_at h hx',D.double_at h hy]; decide
  obtain ⟨p,b,e⟩ := side_exhaust (D.double_at h hx')
  have zero : 0 ∈ D.label x := D.mem_label.mpr hx
  have hb : b = false := by
    rw [e] at zero
    cases b <;> simp_all [side]
  subst b
  refine ⟨p,x,y,mem_filter.mpr ⟨mem_erase.mpr ⟨?_,hk⟩,e⟩,
    mem_filter.mpr ⟨mem_erase.mpr ⟨?_,hy'.2⟩,?_⟩,?_⟩
  · rintro rfl; contradiction
  · exact fun he => ho (he ▸ hy'.1)
  · rw [eq,e,← side_flip]; rfl
  · apply Eq.symm
    apply eq_of_subset_of_card_le (insert_subset hx' (singleton_subset_iff.mpr hy))
    simp [k,ne.symm]

theorem two_index (h : D.Two l) :
    ∃ p, ∀ q b, D.touches l q b ↔ q = p := by
  obtain ⟨p,x,y,hx,hy,s⟩ := D.two_shape h
  refine ⟨p,fun q b => ?_⟩
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨hz,hg⟩ := mem_inter.mp hz
    have t := D.occupied hg hz
    rw [s,mem_insert,mem_singleton] at t
    rcases t with rfl | rfl
    · exact (D.group_unique hg hx).1
    · exact (D.group_unique hg hy).1
  · rintro rfl
    have x' : x ∈ A.block l \ D.zeros := by rw [s]; simp
    have y' : y ∈ A.block l \ D.zeros := by rw [s]; simp
    cases b
    · exact ⟨x,mem_inter.mpr ⟨(A.mem_block.mp (mem_sdiff.mp x').1).1,hx⟩⟩
    · exact ⟨y,mem_inter.mpr ⟨(A.mem_block.mp (mem_sdiff.mp y').1).1,hy⟩⟩

theorem packet_partition (h : D.Two l) : ∃! p, l ∈ D.packet p := by
  obtain ⟨p,hp⟩ := D.two_index h
  exact ⟨p,D.mem_packet.mpr ⟨h,(hp p false).mpr rfl⟩,
    fun q hq => (hp q false).mp (D.mem_packet.mp hq).2⟩

theorem packet_iff (h : D.Two l) (b : Bool) :
    l ∈ D.packet p ↔ D.touches l p b := by
  obtain ⟨q,e⟩ := D.two_index h
  rw [D.mem_packet,e,e]
  exact and_iff_right h

theorem touches_once (hl : l ∈ A.sec) (ho : D.o ∉ A.pts l) (p) (b) :
    (A.pts l ∩ D.group p b).card ≤ 1 := by
  obtain ⟨i,j,ne,e⟩ := card_eq_two.mp (side_size p b)
  rw [D.group_eq p b ne e,inter_erase]
  exact le_trans (card_le_card (erase_subset _ _)) (D.off_pair hl ho i j ne)

theorem packet_hits (h : l ∈ D.packet p) (b : Bool) :
    (A.pts l ∩ D.group p b).card = 1 := by
  have hk := (D.mem_packet.mp h).1
  have hn := (D.exterior_of_edge hk.1 (Or.inr hk.2)).2
  exact le_antisymm (D.touches_once hk.1 hn p b)
    (card_pos.mpr ((D.packet_iff hk b).mp h))

end TomarPencil.Pencil
