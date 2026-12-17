import MathProofs.TomarPencil.Extension

/-! A plane cutting the axis in a single point supplies a TD(4,3) on the
first four columns. Its nine rows use every fifth-column symbol once. -/
namespace TomarPencil
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {A : Arc P L}

structure TD.Subarray (T : TD P L) (E S : Finset P) where
  rows : Finset L
  sub : rows ⊆ T.rows
  nine : rows.card = 9
  three : ∀ U ∈ T.columns, U ≠ E → (U ∩ S).card = 3
  restrict : ∀ l ∈ rows, ∀ U ∈ T.columns, U ≠ E → T.symbols l ∩ U ⊆ S
  pairs : ∀ U ∈ T.columns, U ≠ E → ∀ V ∈ T.columns, V ≠ E → U ≠ V →
    ∀ x ∈ U ∩ S, ∀ y ∈ V ∩ S, ∃! l, l ∈ rows ∧ x ∈ T.symbols l ∧ y ∈ T.symbols l
  fifth : ∀ x ∈ E, ∃! l, l ∈ rows ∧ x ∈ T.symbols l

namespace Axis
variable (F : Axis A) {Y X U : Finset P}

def internal (Y : Finset P) := F.trans.filter fun l => A.block l ⊆ Y

omit [DecidableEq L] in
theorem three_symbols (hY : A.Closed Y) (hn : ¬ A.block F.line ⊆ Y)
    (hX : X ∈ F.planes) : (F.part X ∩ Y).card = 3 := by
  have n : X ≠ Y := by rintro rfl; exact hn (F.common _ hX)
  have t := card_sdiff_add_card_inter (X ∩ Y) (A.block F.line)
  have k : X ∩ Y ∩ A.block F.line = A.pts F.line ∩ Y := by
    ext z
    rw [mem_inter,mem_inter,mem_inter]
    exact ⟨fun h => ⟨(A.mem_block.mp h.2).1,h.1.2⟩,fun h => by
      have v := A.mem_block.mpr (show z ∈ A.pts F.line ∧ z ∈ A.K from ⟨h.1,hY.sub h.2⟩)
      exact ⟨⟨F.common _ hX v,h.2⟩,v⟩⟩
  rw [k,A.trace_one hY F.sec hn,Arc.inter_size (F.closed _ hX) hY n] at t
  have u : F.part X ∩ Y = (X ∩ Y) \ A.block F.line := by
    ext z; simp only [part,mem_inter,mem_sdiff]; tauto
  rw [u]; omega

omit [DecidableEq L] in
theorem fifth_symbol (hY : A.Closed Y) (hn : ¬ A.block F.line ⊆ Y)
    (x) (hx : x ∈ F.extra) : ∃! l, l ∈ F.internal Y ∧ x ∈ A.pts l := by
  have k := card_eq_one_iff_existsUnique.mp (A.one_inside hY (mem_sdiff.mp hx).2)
  obtain ⟨l,hl,uniq⟩ := k
  obtain ⟨u,v⟩ := mem_filter.mp hl
  obtain ⟨hs,a⟩ := A.mem_pencil.mp u
  have ne : l ≠ F.line := by rintro rfl; contradiction
  have w := (F.trans_iff hs ne).mpr ⟨x,hx,a⟩
  refine ⟨l,⟨mem_filter.mpr ⟨w,v⟩,a⟩,?_⟩
  rintro m ⟨hm,b⟩
  obtain ⟨t,s⟩ := mem_filter.mp hm
  exact uniq m (mem_filter.mpr ⟨A.mem_pencil.mpr ⟨(mem_filter.mp t).1,b⟩,s⟩)

def subarray (hY : A.Closed Y) (hn : ¬ A.block F.line ⊆ Y) :
    F.design.Subarray F.extra Y where
  rows := F.internal Y
  sub := filter_subset _ _
  nine := by
    have t := sum_hits _ A.pts _ 1 (F.fifth_symbol hY hn)
      (fun _ hl => F.trans_extra (mem_filter.mp hl).1)
    rw [mul_one,F.extra_size] at t
    exact t
  three := by
    intro U hu n
    obtain ⟨X,hX,rfl⟩ := mem_image.mp ((mem_insert.mp hu).resolve_left n)
    exact F.three_symbols hY hn hX
  restrict := by
    intro l hl U hu n x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    exact (mem_filter.mp hl).2 (A.mem_block.mpr ⟨a,(F.group_in
      ((mem_insert.mp hu).resolve_left n) b).1⟩)
  pairs := by
    intro U hu nu V hv nv ne x hx y hy
    obtain ⟨a,b⟩ := mem_inter.mp hx
    obtain ⟨c,d⟩ := mem_inter.mp hy
    have diff : x ≠ y := by rintro rfl; exact ne (F.col_unique hu hv a c)
    obtain ⟨l,⟨hl,s,t⟩,w⟩ := F.across ((mem_insert.mp hu).resolve_left nu) hv ne a c
    have two : 1 < (A.pts l ∩ Y).card := one_lt_card.mpr
      ⟨x,mem_inter.mpr ⟨s,b⟩,y,mem_inter.mpr ⟨t,d⟩,diff⟩
    refine ⟨l,⟨mem_filter.mpr ⟨hl,hY.close l (mem_filter.mp hl).1 two⟩,s,t⟩,?_⟩
    intro m h
    exact w m ⟨(mem_filter.mp h.1).1,h.2⟩
  fifth := F.fifth_symbol hY hn

end Axis
end TomarPencil
