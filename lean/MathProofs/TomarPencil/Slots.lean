import MathProofs.TomarPencil.Free

/-! A slot is a point/zero pair still unused by its packet. Prove a bijection
with the one-zero lines on that side and locate these lines on the radial. -/
namespace TomarPencil.Pencil
open Finset
variable {P L : Type*} [DecidableEq P] {A : Arc P L}
variable (D : Pencil A) {x u v z w : P} {l m d : L} {i : Fin 4} {p q : Fin 3} {b c : Bool}

def One (l : L) := l ∈ A.sec ∧ D.z l = 1

def Carries (l : L) (p : Fin 3) (b : Bool) (u z : P) : Prop :=
  D.One l ∧ u ∈ D.group p b ∧ z ∈ D.zeros ∧ u ∈ A.pts l ∧ z ∈ A.pts l

def extraAt (i : Fin 4) (x : P) (p : Fin 3) (u z : P) : Prop :=
  ∃ l ∈ A.pencil x, D.Carries l p (facing i p) u z

theorem carries_slot (h : D.Carries l p b u z) : D.board.Slot p b u z := by
  obtain ⟨hl,hu,hz,ha,hc⟩ := h
  refine ⟨hu,hz,?_⟩
  rintro ⟨m,hm,um,zm⟩
  have hn : u ≠ z := by rintro rfl; exact D.group_nonzero hu hz
  have ht := (D.mem_packet.mp hm).1
  have e := (A.join _ (D.group_point hu).1 z hn).unique ⟨hl.1,ha,hc⟩
    ⟨ht.1,(A.mem_block.mp (mem_sdiff.mp um).1).1,(mem_inter.mp zm).1⟩
  exact absurd (hl.2.symm.trans ((congrArg D.z e).trans ht.2)) (by decide)

theorem slot_line (h : D.board.Slot p b u z) : ∃! l, D.Carries l p b u z := by
  obtain ⟨hu,hz,hn⟩ := h
  have un := D.group_nonzero hu
  have ne : u ≠ z := by rintro rfl; contradiction
  obtain ⟨l,⟨hl,a,t⟩,uniq⟩ := A.join u (D.group_point hu).1 z ne
  have k : 0 < D.z l := card_pos.mpr ⟨z,mem_inter.mpr ⟨t,hz⟩⟩
  have hi : D.inside l = 0 := by
    by_contra h
    rw [D.z_inside h] at k
    exact (lt_irrefl 0) k
  have ho : D.o ∉ A.pts l := by
    intro ho
    have hz' := D.zero_radial hz (A.mem_pencil.mpr ⟨hl,ho⟩) t
    apply un
    have hu' : u ∈ D.tripleOn l := mem_erase.mpr
      ⟨(D.group_point hu).2,A.mem_block.mpr ⟨a,(D.group_point hu).1⟩⟩
    rw [D.zero_triple hz'] at hu'
    exact (mem_inter.mp hu').2
  have one : D.z l = 1 := by
    rcases D.exterior hl ho hi with s | s
    · exact s
    have hp := (D.packet_iff ⟨hl,s⟩ b).mpr (show D.touches l p b from ⟨u,mem_inter.mpr ⟨a,hu⟩⟩)
    exact (hn ⟨l,hp,D.occupied hu a,mem_inter.mpr ⟨t,hz⟩⟩).elim
  exact ⟨l,⟨⟨hl,one⟩,hu,hz,a,t⟩,fun m hm => uniq m ⟨hm.1.1,hm.2.2.2⟩⟩

theorem carries_unique (h : D.Carries l p b u z) (k : D.Carries l q c v w) :
    p = q ∧ b = c ∧ u = v ∧ z = w := by
  obtain ⟨⟨hl,hh⟩,hu,hz,a,t⟩ := h
  obtain ⟨_,hv,hw,f,g⟩ := k
  have eq : z = w := card_le_one.mp (show (A.pts l ∩ D.zeros).card ≤ 1 from hh.le)
    z (mem_inter.mpr ⟨t,hz⟩) w (mem_inter.mpr ⟨g,hw⟩)
  have uv : u = v := by
    by_contra ne
    have dis := D.exterior_double hl (D.exterior_of_edge hl (Or.inl hh)).1 a f ne
    have e : D.label v = (D.label u)ᶜ := by
      apply eq_of_subset_of_card_le
      · exact fun _ hh => mem_compl.mpr (disjoint_left.mp dis.symm hh)
      rw [card_compl,(mem_filter.mp hu).2,(mem_filter.mp hv).2,side_size,side_size]
      decide
    have hv' : v ∈ D.group p (!b) := by
      refine mem_filter.mpr ⟨(mem_filter.mp hv).1,?_⟩
      rw [e,(mem_filter.mp hu).2,side_flip]
    have two := (D.mem_packet.mp (D.through_cell hu hv' hl a f)).1.2
    omega
  subst v
  exact ⟨(D.group_unique hu hv).1,(D.group_unique hu hv).2,rfl,eq⟩

theorem on_singleton (hd : d ∈ A.pencil D.o) (hm : D.mark d = {i})
    (hu : u ∈ D.group p (facing i p)) (a : u ∈ A.pts l)
    (hl : l ∈ A.sec) (hi : D.inside l = 0) :
    ∃! x, x ∈ A.pts d \ A.K ∧ l ∈ A.pencil x := by
  have hxi : u ∈ D.X i := by
    rw [← D.mem_label,(mem_filter.mp hu).2,facing_spec]
  have hg : A.block d ⊆ D.X i := D.mem_mark.mp (by rw [hm]; simp)
  have h : Disjoint (A.block d) (A.block l) := by
    rw [disjoint_left]
    intro y hy hy'
    have e := (D.trace_unique hl hi i).unique ⟨(A.mem_block.mp hy').1,hg hy⟩ ⟨a,hxi⟩
    subst y
    have k := D.label_radial hd hy (D.group_point hu).2
    have c := congrArg Finset.card k
    rw [(mem_filter.mp hu).2,side_size,hm,card_singleton] at c
    contradiction
  obtain ⟨x,⟨hx,ha,hb⟩,s⟩ := A.common_row (A.mem_pencil.mp hd).1 hl h
  exact ⟨x,⟨mem_sdiff.mpr ⟨(A.mem_pencil.mp ha).2,hx⟩,hb⟩,fun y hy =>
    s y ⟨(mem_sdiff.mp hy.1).2,A.mem_pencil.mpr
      ⟨(A.mem_pencil.mp hd).1,(mem_sdiff.mp hy.1).1⟩,hy.2⟩⟩

variable [DecidableEq L]

theorem extra_iff (hx : x ∈ A.pts d \ A.K) (hd : d ∈ A.pencil D.o)
    (i : Fin 4) (p : Fin 3) :
    l ∈ D.uses x d p (facing i p) \ D.cells x p ↔
      l ∈ A.pencil x ∧ ∃ u z, D.Carries l p (facing i p) u z := by
  constructor
  · intro h
    obtain ⟨h,hn⟩ := mem_sdiff.mp h
    obtain ⟨hm,hi,u,hu⟩ := mem_filter.mp h
    obtain ⟨ne,hl⟩ := mem_erase.mp hm
    obtain ⟨hs,ha⟩ := A.mem_pencil.mp hl
    have k := A.mem_pencil.mpr ⟨(A.mem_pencil.mp hd).1,(mem_sdiff.mp hx).1⟩
    have ho : D.o ∉ A.pts l := fun h => disjoint_left.mp
      (A.row_disjoint (mem_sdiff.mp hx).2 hl k ne)
      (A.mem_block.mpr ⟨h,D.centre_mem⟩) (A.mem_block.mpr ⟨(A.mem_pencil.mp hd).2,D.centre_mem⟩)
    have one := (D.exterior hs ho hi).resolve_right (fun e =>
      hn (mem_filter.mpr ⟨(D.packet_iff ⟨hs,e⟩ (facing i p)).mpr ⟨u,hu⟩,ha⟩))
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (A.pts l ∩ D.zeros).card from Nat.lt_of_lt_of_eq Nat.zero_lt_one one.symm)
    exact ⟨hl,u,z,⟨hs,one⟩,(mem_inter.mp hu).2,(mem_inter.mp hz).2,
      (mem_inter.mp hu).1,(mem_inter.mp hz).1⟩
  · rintro ⟨hl,u,z,⟨hs,one⟩,hu,_,a,_⟩
    obtain ⟨hi,ho⟩ := D.exterior_of_edge hs (Or.inl one)
    have ne : l ≠ d := by rintro rfl; exact ho (A.mem_pencil.mp hd).2
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hl⟩,hi,u,mem_inter.mpr ⟨a,hu⟩⟩,?_⟩
    intro h
    have two := (D.mem_packet.mp (mem_filter.mp h).1).1.2
    omega

end TomarPencil.Pencil
