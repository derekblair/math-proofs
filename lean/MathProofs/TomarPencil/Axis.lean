import MathProofs.TomarPencil.Fourth
import MathProofs.TomarPencil.Covers

/-! Four closed planes on an axis and their disjoint affine parts. -/
namespace TomarPencil
open Finset
variable {P L : Type*} [DecidableEq P] {A : Arc P L}

structure Axis (A : Arc P L) where
  line : L
  sec : line ∈ A.sec
  planes : Finset (Finset P)
  four : planes.card = 4
  closed : ∀ X ∈ planes, A.Closed X
  common : ∀ X ∈ planes, A.block line ⊆ X
  cover : ∀ x ∈ A.K, ∃ X ∈ planes, x ∈ X

theorem Arc.axis_of_three {l : L} {X Y Z : Finset P} (hl : l ∈ A.sec)
    (hX : A.Closed X) (hY : A.Closed Y) (hZ : A.Closed Z)
    (x : A.block l ⊆ X) (y : A.block l ⊆ Y) (z : A.block l ⊆ Z)
    (xy : X ≠ Y) (xz : X ≠ Z) (yz : Y ≠ Z) : ∃ F : Axis A, F.line = l ∧ Z ∈ F.planes := by
  have n := A.block_card hl
  obtain ⟨W,hW,wx,wy,wz,c⟩ := Arc.fourth hX hY hZ n x
    (Arc.meet_eq hX hY xy n x y) (Arc.meet_eq hX hZ xz n x z) (Arc.meet_eq hY hZ yz n y z)
  have diff (T) (e : T ∩ W = A.block l) : T ≠ W := by
    rintro rfl
    rw [inter_self] at e
    have k := hW.size
    rw [e,n] at k; contradiction
  have w : A.block l ⊆ W := by rw [← wx]; exact inter_subset_right
  refine ⟨⟨l,hl,{X,Y,Z,W},by simp [xy,xz,yz,diff _ wx,diff _ wy,diff _ wz],?_,?_,?_⟩,rfl,by simp⟩
  · intro T h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> assumption
  · intro T h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> assumption
  intro p hp
  rw [← c,mem_union,mem_union,mem_union] at hp
  rcases hp with ((a | a) | a) | a
  · exact ⟨X,by simp,a⟩
  · exact ⟨Y,by simp,a⟩
  · exact ⟨Z,by simp,a⟩
  · exact ⟨W,by simp,a⟩

theorem Arc.axis_of_failure (h : ¬ A.LineCap) : Nonempty (Axis A) := by
  unfold Arc.LineCap at h
  push Not at h
  obtain ⟨l,hl,X,Y,Z,hX,hY,hZ,x,y,z,xy,xz,yz⟩ := h
  obtain ⟨F,_⟩ := axis_of_three hl hX hY hZ x y z xy xz yz
  exact ⟨F⟩

namespace Axis
variable (F : Axis A) {x y : P} {X Y U V : Finset P} {l : L}

def part (X : Finset P) := X \ A.block F.line
def groups := F.planes.image F.part
def extra := A.pts F.line \ A.K
def cols := insert F.extra F.groups
def trans := A.sec.filter fun l => Disjoint (A.block l) (A.block F.line)

theorem part_size (h : X ∈ F.planes) : (F.part X).card = 9 := by
  rw [part,card_sdiff_of_subset (F.common _ h),(F.closed _ h).size,A.block_card F.sec]

theorem extra_size : F.extra.card = 9 := Arc.outside_count F.sec

theorem part_unique (hX : X ∈ F.planes) (hY : Y ∈ F.planes)
    (hx : x ∈ F.part X) (hy : x ∈ F.part Y) : X = Y := by
  by_contra ne
  have t := Arc.meet_eq (F.closed _ hX) (F.closed _ hY) ne (A.block_card F.sec)
    (F.common _ hX) (F.common _ hY)
  exact (mem_sdiff.mp hx).2 (t ▸ (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1⟩ :
    x ∈ X ∩ Y))

theorem group_in (hu : U ∈ F.groups) (hx : x ∈ U) : x ∈ A.K ∧ x ∉ A.pts F.line := by
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hu
  have k := (F.closed _ hX).sub (mem_sdiff.mp hx).1
  exact ⟨k,fun a => (mem_sdiff.mp hx).2 (A.mem_block.mpr ⟨a,k⟩)⟩

theorem extra_new : F.extra ∉ F.groups := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < F.extra.card by rw [F.extra_size]; decide)
  exact fun h => (mem_sdiff.mp hx).2 (F.group_in h hx).1

theorem cols_count : F.cols.card = 5 := by
  have i : Set.InjOn F.part (↑F.planes) := by
    intro X hX Y hY e
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (F.part X).card by rw [F.part_size hX]; decide)
    exact F.part_unique hX hY hx (e ▸ hx)
  rw [cols,card_insert_of_notMem F.extra_new,groups,card_image_of_injOn i,F.four]

theorem col_size (hu : U ∈ F.cols) : U.card = 9 := by
  rcases mem_insert.mp hu with rfl | h
  · exact F.extra_size
  obtain ⟨X,hX,rfl⟩ := mem_image.mp h
  exact F.part_size hX

theorem col_unique (hu : U ∈ F.cols) (hv : V ∈ F.cols)
    (hx : x ∈ U) (hy : x ∈ V) : U = V := by
  rcases mem_insert.mp hu with rfl | hu <;> rcases mem_insert.mp hv with rfl | hv
  · rfl
  · exact ((mem_sdiff.mp hx).2 (F.group_in hv hy).1).elim
  · exact ((mem_sdiff.mp hy).2 (F.group_in hu hx).1).elim
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hu
  obtain ⟨Y,hY,rfl⟩ := mem_image.mp hv
  exact congrArg F.part (F.part_unique hX hY hx hy)

end Axis
end TomarPencil
