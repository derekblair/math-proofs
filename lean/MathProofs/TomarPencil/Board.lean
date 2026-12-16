import MathProofs.TomarPencil.SingletonRows
import MathProofs.TomarPencil.Concentration

/-! The combinatorial input to the search. Vertices and edge names can have
arbitrary types. Only the finite subsets specified below participate. -/
namespace TomarPencil
open Finset

structure Board (P L : Type*) where
  Z : Finset P
  parts : Finset (Finset P)
  pool : Fin 3 → Bool → Finset P
  grid : Fin 3 → Finset L
  ends : L → Finset P
  posts : L → Finset P

variable {P L : Type*} [DecidableEq P] [DecidableEq L]

namespace Board
variable (B : Board P L)

def Cross (x y : P) : Prop := ∀ t ∈ B.parts, x ∈ t → y ∉ t

/-- Characterization of legal two-zero grids, before any symmetry reduction. -/
structure Valid : Prop where
  zeros : B.Z.card = 9
  three : B.parts.card = 3
  part : ∀ t ∈ B.parts, t.card = 3 ∧ t ⊆ B.Z
  split : ∀ z ∈ B.Z, ∃! t, t ∈ B.parts ∧ z ∈ t
  size : ∀ p, (B.grid p).card = 9
  points : ∀ p b, (B.pool p b).card = 3
  apart : ∀ p b q c x, x ∈ B.pool p b → x ∈ B.pool q c → p = q ∧ b = c
  index : ∀ p q l, l ∈ B.grid p → l ∈ B.grid q → p = q
  edge : ∀ p, ∀ l ∈ B.grid p, (B.ends l).card = 2 ∧ B.ends l ⊆ B.Z ∧
    ∀ x ∈ B.ends l, ∀ y ∈ B.ends l, x ≠ y → B.Cross x y
  complete : ∀ x ∈ B.Z, ∀ y ∈ B.Z, x ≠ y → B.Cross x y →
    ∃! l, (∃ p, l ∈ B.grid p) ∧ x ∈ B.ends l ∧ y ∈ B.ends l
  coordinates : ∀ p, ∀ l ∈ B.grid p, (B.posts l).card = 2 ∧
    ∀ b, (B.posts l ∩ B.pool p b).card = 1
  square : ∀ p, ∀ x ∈ B.pool p false, ∀ y ∈ B.pool p true,
    ∃! l, l ∈ B.grid p ∧ x ∈ B.posts l ∧ y ∈ B.posts l
  matching : ∀ p b, ∀ u ∈ B.pool p b, ∀ l ∈ B.grid p, ∀ m ∈ B.grid p,
    l ≠ m → u ∈ B.posts l → u ∈ B.posts m → Disjoint (B.ends l) (B.ends m)

def Free : Prop := ∀ p, ∀ U ∈ B.parts, ∀ V ∈ B.parts, U ≠ V →
  ¬ ∀ l ∈ B.grid p, B.ends l ⊆ U ∪ V

def Slot (p : Fin 3) (b : Bool) (u z : P) : Prop :=
  u ∈ B.pool p b ∧ z ∈ B.Z ∧ ¬ ∃ l ∈ B.grid p, u ∈ B.posts l ∧ z ∈ B.ends l

/-- A cover uses exactly one cell and one eligible slot of each packet in
each row. No two objects in a row can reuse a zero or a double point. -/
structure Cover (i : Fin 4) where
  rows : Finset P
  pick : P → Fin 3 → L → Prop
  fill : P → Fin 3 → P → P → Prop
  size : rows.card = 9
  pick_in : ∀ r ∈ rows, ∀ p l, pick r p l → l ∈ B.grid p
  fill_in : ∀ r ∈ rows, ∀ p u z, fill r p u z → B.Slot p (facing i p) u z
  one_cell : ∀ r ∈ rows, ∀ p, ∃! l, pick r p l
  one_slot : ∀ r ∈ rows, ∀ p, ∃! w : P × P, fill r p w.1 w.2
  all_cells : ∀ p, ∀ l ∈ B.grid p, ∃! r, r ∈ rows ∧ pick r p l
  all_slots : ∀ p u z, B.Slot p (facing i p) u z → ∃! r, r ∈ rows ∧ fill r p u z
  cells_disjoint : ∀ r ∈ rows, ∀ p q l m, p ≠ q → pick r p l → pick r q m →
    Disjoint (B.ends l) (B.ends m)
  slots_disjoint : ∀ r ∈ rows, ∀ p q u v z w, p ≠ q → fill r p u z → fill r q v w → z ≠ w
  avoid : ∀ r ∈ rows, ∀ p q l u z, pick r p l → fill r q u z →
    z ∉ B.ends l ∧ u ∉ B.posts l

end Board

namespace Pencil
variable {A : Arc P L} (D : Pencil A) {x y : P} {d l : L} {p : Fin 3}

def board : Board P L where
  Z := D.zeros
  parts := D.zeroDirs.image D.tripleOn
  pool := D.group
  grid := D.packet
  ends := D.edge
  posts l := A.block l \ D.zeros

omit [DecidableEq L] in
theorem cross_iff (hx : x ∈ D.zeros) (hy : y ∈ D.zeros) (hl : l ∈ A.sec)
    (a : x ∈ A.pts l) (b : y ∈ A.pts l) (ne : x ≠ y) :
    D.board.Cross x y ↔ D.o ∉ A.pts l := by
  constructor
  · intro h ho
    have hz := D.zero_radial hx (A.mem_pencil.mpr ⟨hl,ho⟩) a
    apply h (D.tripleOn l) (mem_image_of_mem D.tripleOn hz)
    · rw [D.zero_triple hz]; exact mem_inter.mpr ⟨a,hx⟩
    · rw [D.zero_triple hz]; exact mem_inter.mpr ⟨b,hy⟩
  intro ho t ht ha hb
  obtain ⟨d,hd,rfl⟩ := mem_image.mp ht
  obtain ⟨hs,hc⟩ := A.mem_pencil.mp (mem_filter.mp hd).1
  have e := (A.join x (D.mem_zeros.mp hx).1 y ne).unique ⟨hl,a,b⟩
    ⟨hs,(A.mem_block.mp (mem_erase.mp ha).2).1,(A.mem_block.mp (mem_erase.mp hb).2).1⟩
  exact ho (e.symm ▸ hc)

omit [DecidableEq L] in
theorem board_valid : D.board.Valid := by
  constructor
  · exact D.zero_count
  · have h : Set.InjOn D.tripleOn (↑D.zeroDirs) := by
      intro l hl m hm e
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (D.tripleOn l).card by
        rw [D.triple_size (mem_filter.mp hl).1]; decide)
      exact D.at_centre (mem_filter.mp hl).1 (mem_filter.mp hm).1 hx (e ▸ hx)
    exact (card_image_of_injOn h).trans D.zero_dirs_size
  · intro t ht
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ht
    exact ⟨D.triple_size (mem_filter.mp hd).1,by rw [D.zero_triple hd]; exact inter_subset_right⟩
  · intro z hz
    obtain ⟨d,⟨hd,h⟩,u⟩ := D.zero_partition hz
    refine ⟨D.tripleOn d,⟨mem_image_of_mem _ hd,h⟩,?_⟩
    rintro t ⟨ht,hz⟩
    obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
    exact congrArg D.tripleOn (u m ⟨hm,hz⟩)
  · exact D.packet_size
  · exact D.group_size
  · exact fun _ _ _ _ _ h k => D.group_unique h k
  · exact fun _ _ _ h k => (D.packet_partition (D.mem_packet.mp h).1).unique h k
  · intro p l h
    obtain ⟨ht,_⟩ := D.mem_packet.mp h
    refine ⟨ht.2,inter_subset_right,?_⟩
    intro x hx y hy hn
    obtain ⟨a,hx⟩ := mem_inter.mp hx
    obtain ⟨b,hy⟩ := mem_inter.mp hy
    exact (D.cross_iff hx hy ht.1 a b hn).mpr (D.exterior_of_edge ht.1 (Or.inr ht.2)).2
  · intro x hx y hy hn cross
    obtain ⟨l,⟨hl,a,b⟩,u⟩ := A.join x (D.mem_zeros.mp hx).1 y hn
    have two := D.zero_join hx hy hn hl a b ((D.cross_iff hx hy hl a b hn).mp cross)
    refine ⟨l,⟨(D.packet_partition two).exists,mem_inter.mpr ⟨a,hx⟩,mem_inter.mpr ⟨b,hy⟩⟩,?_⟩
    rintro m ⟨⟨p,hp⟩,hm,ht⟩
    exact u m ⟨(D.mem_packet.mp hp).1.1,(mem_inter.mp hm).1,(mem_inter.mp ht).1⟩
  · intro p l h
    have t := (D.mem_packet.mp h).1
    have v := D.nonzero_count t.1
    rw [t.2] at v
    refine ⟨show (A.block l \ D.zeros).card = 2 by omega,?_⟩
    intro b
    have e : D.board.posts l ∩ D.board.pool p b = A.pts l ∩ D.group p b := by
      ext x
      rw [mem_inter,mem_inter]
      exact ⟨fun ⟨a,z⟩ => ⟨(A.mem_block.mp (mem_sdiff.mp a).1).1,z⟩,
        fun ⟨a,z⟩ => ⟨D.occupied z a,z⟩⟩
    rw [e,D.packet_hits h]
  · intro p x hx y hy
    obtain ⟨l,⟨hl,a,b⟩,u⟩ := D.grid_cell hx hy
    exact ⟨l,⟨hl,D.occupied hx a,D.occupied hy b⟩,fun m h =>
      u m ⟨h.1,(A.mem_block.mp (mem_sdiff.mp h.2.1).1).1,(A.mem_block.mp (mem_sdiff.mp h.2.2).1).1⟩⟩
  · intro p b u hu l hl m hm ne a c
    exact D.stripe_disjoint hu
      (A.mem_pencil.mpr ⟨(D.mem_packet.mp hl).1.1,(A.mem_block.mp (mem_sdiff.mp a).1).1⟩)
      (A.mem_pencil.mpr ⟨(D.mem_packet.mp hm).1.1,(A.mem_block.mp (mem_sdiff.mp c).1).1⟩) ne

end Pencil
end TomarPencil
