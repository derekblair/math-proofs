import MathProofs.TomarPencil.Axis

/-! Recover the transversal design with five groups of nine symbols. -/
namespace TomarPencil
open Finset
variable {P L : Type*} [DecidableEq P] {A : Arc P L}

/-- A row is specified by its incidences with symbols in the five columns. -/
structure TD (P L : Type*) [DecidableEq P] where
  columns : Finset (Finset P)
  rows : Finset L
  symbols : L → Finset P
  five : columns.card = 5
  nine : ∀ U ∈ columns, U.card = 9
  separate : ∀ U ∈ columns, ∀ V ∈ columns, ∀ x ∈ U, x ∈ V → U = V
  count : rows.card = 81
  one : ∀ l ∈ rows, ∀ U ∈ columns, (symbols l ∩ U).card = 1
  orthogonal : ∀ U ∈ columns, ∀ V ∈ columns, U ≠ V →
    ∀ x ∈ U, ∀ y ∈ V, ∃! l, l ∈ rows ∧ x ∈ symbols l ∧ y ∈ symbols l

namespace Axis
variable (F : Axis A) {x y : P} {X U V : Finset P} {l : L}

theorem trans_iff (hl : l ∈ A.sec) (h : l ≠ F.line) :
    l ∈ F.trans ↔ ∃ x ∈ F.extra, x ∈ A.pts l := by
  have meet := A.meet l hl _ F.sec h
  constructor
  · intro t
    obtain ⟨x,⟨a,b⟩,_⟩ := meet
    exact ⟨x,mem_sdiff.mpr ⟨b,fun k => disjoint_left.mp (mem_filter.mp t).2
      (A.mem_block.mpr ⟨a,k⟩) (A.mem_block.mpr ⟨b,k⟩)⟩,a⟩
  rintro ⟨x,hx,a⟩
  refine mem_filter.mpr ⟨hl,disjoint_left.mpr ?_⟩
  intro y h1 h2
  obtain ⟨b,k⟩ := A.mem_block.mp h1
  exact (mem_sdiff.mp hx).2 (meet.unique ⟨b,(A.mem_block.mp h2).1⟩ ⟨a,(mem_sdiff.mp hx).1⟩ ▸ k)

theorem trans_ne (hl : l ∈ F.trans) : l ≠ F.line := by
  rintro rfl
  have h := disjoint_self.mp (mem_filter.mp hl).2
  have n := A.block_card F.sec
  rw [h] at n; contradiction

theorem trans_extra (hl : l ∈ F.trans) : (A.pts l ∩ F.extra).card = 1 := by
  have hs := (mem_filter.mp hl).1
  obtain ⟨x,hx,a⟩ := (F.trans_iff hs (F.trans_ne hl)).mp hl
  apply unique_card
  refine ⟨x,mem_inter.mpr ⟨a,hx⟩,?_⟩
  intro y hy
  obtain ⟨b,hy⟩ := mem_inter.mp hy
  exact (A.meet l hs _ F.sec (F.trans_ne hl)).unique ⟨b,(mem_sdiff.mp hy).1⟩
    ⟨a,(mem_sdiff.mp hx).1⟩

theorem trans_one (hl : l ∈ F.trans) (hX : X ∈ F.planes) :
    (A.pts l ∩ F.part X).card = 1 := by
  obtain ⟨hs,dis⟩ := mem_filter.mp hl
  obtain ⟨x,hx,a⟩ := (F.trans_iff hs (F.trans_ne hl)).mp hl
  have n : ¬ A.block l ⊆ X := by
    intro h
    have u := card_le_one.mp (le_of_eq (A.one_inside (F.closed _ hX) (mem_sdiff.mp hx).2))
    exact F.trans_ne hl (u l (mem_filter.mpr ⟨A.mem_pencil.mpr ⟨hs,a⟩,h⟩)
      F.line (mem_filter.mpr ⟨A.mem_pencil.mpr ⟨F.sec,(mem_sdiff.mp hx).1⟩,F.common _ hX⟩))
  have e : A.pts l ∩ F.part X = A.pts l ∩ X := by
    ext z
    simp only [part,mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,disjoint_left.mp dis
      (A.mem_block.mpr ⟨h.1,(F.closed _ hX).sub h.2⟩)⟩⟩
  rw [e,A.trace_one (F.closed _ hX) hs n]

theorem across (hu : U ∈ F.groups) (hv : V ∈ F.cols) (ne : U ≠ V)
    (hx : x ∈ U) (hy : y ∈ V) : ∃! l, l ∈ F.trans ∧ x ∈ A.pts l ∧ y ∈ A.pts l := by
  obtain ⟨k,n⟩ := F.group_in hu hx
  have d : x ≠ y := by
    rintro rfl
    exact ne (F.col_unique (mem_insert_of_mem hu) hv hx hy)
  obtain ⟨l,⟨hl,a,b⟩,u⟩ := A.join x k y d
  refine ⟨l,⟨?_,a,b⟩,fun m h => u m ⟨(mem_filter.mp h.1).1,h.2⟩⟩
  rcases mem_insert.mp hv with rfl | hv
  · exact (F.trans_iff hl (by rintro rfl; contradiction)).mpr ⟨y,hy,b⟩
  obtain ⟨Y,hY,rfl⟩ := mem_image.mp hv
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hu
  refine mem_filter.mpr ⟨hl,disjoint_left.mpr ?_⟩
  intro z hz hr
  have diff : x ≠ z := by rintro rfl; exact (mem_sdiff.mp hx).2 hr
  have two : 1 < (A.pts l ∩ X).card := one_lt_card.mpr
    ⟨x,mem_inter.mpr ⟨a,(mem_sdiff.mp hx).1⟩,z,
      mem_inter.mpr ⟨(A.mem_block.mp hz).1,F.common _ hX hr⟩,diff⟩
  have sy := (F.closed _ hX).close l hl two (A.mem_block.mpr
    ⟨b,(F.closed _ hY).sub (mem_sdiff.mp hy).1⟩)
  exact ne (congrArg F.part (F.part_unique hX hY (mem_sdiff.mpr ⟨sy,(mem_sdiff.mp hy).2⟩) hy))

variable [DecidableEq L]

theorem trans_size : F.trans.card = 81 := by
  have h (x) (hx : x ∈ F.extra) : degree F.trans A.pts x = 9 := by
    have e : F.trans.filter (fun l => x ∈ A.pts l) = (A.pencil x).erase F.line := by
      ext l
      rw [mem_filter,mem_erase,A.mem_pencil]
      exact ⟨fun ⟨t,a⟩ => ⟨F.trans_ne t,(mem_filter.mp t).1,a⟩,
        fun ⟨n,hl,a⟩ => ⟨(F.trans_iff hl n).mpr ⟨x,hx,a⟩,a⟩⟩
    rw [degree,e,card_erase_of_mem (A.mem_pencil.mpr ⟨F.sec,(mem_sdiff.mp hx).1⟩),
      A.pencil_out (mem_sdiff.mp hx).2]
  have w := count_reverse F.trans A.pts F.extra
  rw [sum_congr rfl h,sum_congr rfl (fun _ h => F.trans_extra h),sum_const,sum_const,F.extra_size] at w
  simpa using w.symm

def design : TD P L where
  columns := F.cols
  rows := F.trans
  symbols := A.pts
  five := F.cols_count
  nine _ h := F.col_size h
  separate _ h _ t _ a b := F.col_unique h t a b
  count := F.trans_size
  one := by
    intro l hl U hu
    rcases mem_insert.mp hu with rfl | h
    · exact F.trans_extra hl
    obtain ⟨X,hX,rfl⟩ := mem_image.mp h
    exact F.trans_one hl hX
  orthogonal := by
    intro U hu V hv ne x hx y hy
    rcases mem_insert.mp hu with rfl | h
    · have k := (mem_insert.mp hv).resolve_left (Ne.symm ne)
      simpa only [and_comm, and_left_comm, and_assoc] using
        F.across k (mem_insert_self _ _) (Ne.symm ne) hy hx
    exact F.across h hv ne hx hy

end Axis
end TomarPencil
