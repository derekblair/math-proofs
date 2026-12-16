import MathProofs.TomarPencil.AlignedExclusion

/-! Bounds on the number of closed subplanes. Each line belongs to at
most two planes unless it is an axis. The two cases use the pencil
exclusion and the aligned rejection, respectively. -/
namespace TomarPencil
open Finset

variable {P L : Type*} [DecidableEq P] {A : Arc P L} {X Y : Finset P}

/-- Any two distinct closed planes intersect in a block. -/
theorem Arc.inter_block (x : A.Closed X) (y : A.Closed Y) (ne : X ≠ Y) :
    ∃ l ∈ A.sec, X ∩ Y = A.block l := by
  obtain ⟨p,hp,q,hq,n⟩ := one_lt_card.mp (show 1 < (X ∩ Y).card by
    rw [Arc.inter_size x y ne]; decide)
  obtain ⟨a,b⟩ := mem_inter.mp hp
  obtain ⟨c,d⟩ := mem_inter.mp hq
  obtain ⟨l,⟨hl,u,v⟩,_⟩ := A.join p (x.sub a) q n
  have line {Z} (z : A.Closed Z) (i : p ∈ Z) (j : q ∈ Z) : A.block l ⊆ Z :=
    z.close l hl (one_lt_card.mpr ⟨p,mem_inter.mpr ⟨u,i⟩,q,mem_inter.mpr ⟨v,j⟩,n⟩)
  exact ⟨l,hl,Arc.meet_eq x y ne (A.block_card hl) (line x a c) (line y b d)⟩

/-- At any point on an axis, at most one plane through the point can
avoid containing the axis. Otherwise their line gives a second axis. -/
theorem Axis.off_unique (F : Axis A) {o : P} (h : o ∈ A.block F.line)
    (x : A.Closed X) (y : A.Closed Y) (hx : o ∈ X) (hy : o ∈ Y)
    (nx : X ∉ F.planes) (ny : Y ∉ F.planes) : X = Y := by
  by_contra ne
  obtain ⟨l,hl,e⟩ := Arc.inter_block x y ne
  have a : A.block l ⊆ X := by rw [← e]; exact inter_subset_left
  have b : A.block l ⊆ Y := by rw [← e]; exact inter_subset_right
  have k : o ∈ A.block l := by rw [← e]; exact mem_inter.mpr ⟨hx,hy⟩
  obtain ⟨Z,hZ,c⟩ := F.contains_line h k hl
  obtain ⟨G,g,_⟩ := Arc.axis_of_three hl x y (F.closed _ hZ) a b c ne
    (fun t => nx (t.symm ▸ hZ)) (fun t => ny (t.symm ▸ hZ))
  have diff : F.line ≠ G.line := by
    rw [g]
    intro t
    exact nx (F.mem_of_contains x (t.symm ▸ a))
  exact disjoint_left.mp (F.disjoint G diff) h (by rw [g]; exact k)

namespace Arc
variable {S : Finset (Finset P)}

/-- Counting by the four points on one line. Every closed plane meets
it. It suffices to show uniqueness at each point outside the chosen family. -/
private theorem count_rest {l : L} (hl : l ∈ A.sec) (C : Finset (Finset P))
    (closed : ∀ X ∈ S, A.Closed X)
    (unique : ∀ o ∈ A.block l, ∀ X ∈ S, ∀ Y ∈ S,
      o ∈ X → o ∈ Y → X ∉ C → Y ∉ C → X = Y) : S.card ≤ 4 + C.card := by
  let through (o : P) := (S \ C).filter (o ∈ ·)
  have bound (o) (ho : o ∈ A.block l) : (through o).card ≤ 1 := by
    apply card_le_one.mpr
    intro X hx Y hy
    obtain ⟨a,b⟩ := mem_filter.mp hx
    obtain ⟨c,d⟩ := mem_filter.mp hy
    exact unique o ho X (mem_sdiff.mp a).1 Y (mem_sdiff.mp c).1 b d
      (mem_sdiff.mp a).2 (mem_sdiff.mp c).2
  have sub : S \ C ⊆ (A.block l).biUnion through := by
    intro X hx
    have x := closed X (mem_sdiff.mp hx).1
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (A.pts l ∩ X).card by
      rw [A.trace_weight x hl]; omega)
    obtain ⟨u,v⟩ := mem_inter.mp hp
    exact mem_biUnion.mpr ⟨p,A.mem_block.mpr ⟨u,x.sub v⟩,mem_filter.mpr ⟨hx,v⟩⟩
  have k := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ bound)
  rw [A.block_card hl,mul_one] at k
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_right k _)

theorem eight_of_axis (F : Axis A) (closed : ∀ X ∈ S, A.Closed X) : S.card ≤ 8 := by
  have h := count_rest F.sec F.planes closed fun _ ho X hx Y hy =>
    F.off_unique ho (closed X hx) (closed Y hy)
  rwa [F.four] at h

/-- Under the line bound, four planes through a point would be a pencil. -/
theorem three_through (cap : A.LineCap) (closed : ∀ X ∈ S, A.Closed X)
    (o : P) (through : ∀ X ∈ S, o ∈ X) : S.card ≤ 3 := by
  classical
  by_contra! n
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 4) ≤ Fintype.card S by rw [Fintype.card_fin,Fintype.card_coe]; omega)
  let X (i) := (f i).val
  have plane (i) := closed (X i) (f i).property
  have centre (i) := through (X i) (f i).property
  have diff {i j} (ne : i ≠ j) : X i ≠ X j := fun e => ne (f.injective (Subtype.ext e))
  refine (no_pencil (A := A)).false ⟨o,X,plane,centre,?_,?_⟩
  · intro i j ij
    obtain ⟨l,hl,e⟩ := inter_block (plane i) (plane j) (diff ij)
    have k : o ∈ A.block l := by rw [← e]; exact mem_inter.mpr ⟨centre i,centre j⟩
    exact ⟨l,A.mem_pencil.mpr ⟨hl,(A.mem_block.mp k).1⟩,e⟩
  intro p ne i j k ij ik jk hi hj hk
  obtain ⟨l,⟨hl,u,v⟩,_⟩ := A.join p ((plane i).sub hi) o ne
  have line (s) (h : p ∈ X s) := (plane s).close l hl (one_lt_card.mpr
    ⟨p,mem_inter.mpr ⟨u,h⟩,o,mem_inter.mpr ⟨v,centre s⟩,ne⟩)
  rcases cap l hl _ _ _ (plane i) (plane j) (plane k) (line i hi) (line j hj) (line k hk)
    with e|e|e
  · exact diff ij e
  · exact diff ik e
  exact diff jk e

/-- Two planes share four points. Each other plane uses a different one. -/
theorem six_of_cap (cap : A.LineCap) (closed : ∀ X ∈ S, A.Closed X) : S.card ≤ 6 := by
  by_cases n : 1 < S.card
  · obtain ⟨X,hx,Y,hy,ne⟩ := one_lt_card.mp n
    obtain ⟨l,hl,e⟩ := inter_block (closed X hx) (closed Y hy) ne
    suffices S.card ≤ 4 + ({X,Y} : Finset _).card by rwa [card_pair ne] at this
    apply count_rest hl _ closed
    intro o ho U hu V hv u v a b
    rw [← e] at ho
    obtain ⟨x,y⟩ := mem_inter.mp ho
    have k := three_through (S := S.filter (o ∈ ·)) cap
      (fun W hw => closed W (mem_filter.mp hw).1) o (fun _ hw => (mem_filter.mp hw).2)
    simp only [mem_insert,mem_singleton,not_or] at a b
    by_contra d
    exact k.not_gt (three_lt_card.mpr ⟨X,mem_filter.mpr ⟨hx,x⟩,Y,mem_filter.mpr ⟨hy,y⟩,
      U,mem_filter.mpr ⟨hu,u⟩,V,mem_filter.mpr ⟨hv,v⟩,ne,Ne.symm a.1,Ne.symm b.1,
      Ne.symm a.2,Ne.symm b.2,d⟩)
  omega

/-- No line bound is assumed. -/
theorem eight_planes (closed : ∀ X ∈ S, A.Closed X) : S.card ≤ 8 := by
  by_cases cap : A.LineCap
  · exact (six_of_cap cap closed).trans (by decide)
  obtain ⟨F⟩ := axis_of_failure cap
  exact eight_of_axis F closed

end Arc
end TomarPencil
