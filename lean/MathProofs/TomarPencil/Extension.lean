import MathProofs.TomarPencil.Spreads

/-! The finite extension problem for the line bound. The orthogonal array
determines 81 blocks and nine spreads. The other 108 spreads must account
exactly once for each remaining pair of disjoint blocks. -/
namespace TomarPencil
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L]

/-- Block design before choosing any of the 108 free spreads. -/
structure TD.Skeleton (T : TD P L) where
  K : Finset P
  lines : Finset L
  block : L → Finset P
  axis : L
  extra : Finset P
  forty : K.card = 40
  count : lines.card = 130
  four : ∀ l ∈ lines, (block l).card = 4 ∧ block l ⊆ K
  join : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ∃! l, l ∈ lines ∧ x ∈ block l ∧ y ∈ block l
  axis_in : axis ∈ lines
  column : extra ∈ T.columns
  affine : ∀ U ∈ T.columns, U ≠ extra → U ⊆ K \ block axis ∧
    ∀ l ∈ lines, 2 ≤ (block l ∩ (block axis ∪ U)).card → block l ⊆ block axis ∪ U
  trans : T.rows = lines.filter fun l => Disjoint (block l) (block axis)
  trace : ∀ l ∈ T.rows, block l = T.symbols l ∩ K

structure TD.Extension (T : TD P L) extends TD.Skeleton T where
  indices : Finset P
  spread : P → Finset L
  external : extra ⊆ indices
  away : Disjoint K indices
  number : indices.card = 117
  size : ∀ x ∈ indices, (spread x).card = 10 ∧ spread x ⊆ lines
  partition : ∀ x ∈ indices, ∀ y ∈ K, ∃! l, l ∈ spread x ∧ y ∈ block l
  fixed : ∀ x ∈ extra, spread x = insert axis (T.rows.filter fun l => x ∈ T.symbols l)
  remaining : ∀ x ∈ indices, x ∉ extra → axis ∉ spread x ∧ (spread x ∩ T.rows).card = 6
  pairs : ∀ l ∈ lines, ∀ m ∈ lines, Disjoint (block l) (block m) →
    ∃! x, x ∈ indices ∧ l ∈ spread x ∧ m ∈ spread x

/-- The outstanding finite nonextension assertion. A TD alone does not suffice. -/
def NoExtension (P L : Type*) [DecidableEq P] [DecidableEq L] : Prop :=
  ∀ T : TD P L, IsEmpty T.Extension

variable {A : Arc P L}

def Axis.extension (F : Axis A) : F.design.Extension where
  K := A.K
  lines := A.sec
  block := A.block
  axis := F.line
  extra := F.extra
  indices := A.outside
  spread := A.pencil
  forty := A.size
  count := A.sec_size
  four _ h := ⟨A.block_card h,inter_subset_right⟩
  join := by
    intro x hx y hy ne
    simpa only [Arc.mem_block,hx,hy,and_true] using A.join x hx y ne
  axis_in := F.sec
  column := mem_insert_self _ _
  external := fun _ h => A.outside_iff.mpr (mem_sdiff.mp h).2
  away := disjoint_left.mpr fun _ h t => (A.outside_iff.mp t) h
  affine := by
    intro U hu ne
    obtain ⟨X,hX,rfl⟩ := mem_image.mp ((mem_insert.mp hu).resolve_left ne)
    have e : A.block F.line ∪ F.part X = X := by
      ext x
      have t : x ∈ A.block F.line → x ∈ X := fun h => F.common _ hX h
      simp only [part,mem_union,mem_sdiff]; tauto
    rw [e]
    refine ⟨fun x hx => mem_sdiff.mpr ⟨(F.closed _ hX).sub (mem_sdiff.mp hx).1,
      (mem_sdiff.mp hx).2⟩,?_⟩
    intro l hl ht
    exact (F.closed _ hX).close l hl (le_trans ht (card_le_card (inter_subset_inter_right
      (show A.block l ⊆ A.pts l from inter_subset_left))))
  trans := rfl
  trace _ _ := rfl
  number := A.outside_size
  size _ hx := ⟨A.pencil_out (A.outside_iff.mp hx),filter_subset _ _⟩
  partition := by
    intro x hx y hy
    have n : y ≠ x := by rintro rfl; exact (A.outside_iff.mp hx) hy
    simpa only [Arc.mem_block,hy,and_true] using A.pencil_hit hy n
  fixed := by
    intro x hx
    ext l
    rw [mem_insert,mem_filter,A.mem_pencil]
    constructor
    · rintro ⟨hl,a⟩
      by_cases ne : l = F.line
      · exact Or.inl ne
      exact Or.inr ⟨(F.trans_iff hl ne).mpr ⟨x,hx,a⟩,a⟩
    rintro (rfl | ⟨h,a⟩)
    · exact ⟨F.sec,(mem_sdiff.mp hx).1⟩
    exact ⟨(mem_filter.mp h).1,a⟩
  remaining x hx ne := ⟨fun h => ne (mem_sdiff.mpr ⟨(A.mem_pencil.mp h).2,A.outside_iff.mp hx⟩),
    F.six hx ne⟩
  pairs := by
    intro l hl m hm d
    simp only [Arc.outside_iff]
    exact A.common_row hl hm d

theorem lineCap_of_noExtension (h : NoExtension P L) : A.LineCap := by
  by_contra hn
  obtain ⟨F⟩ := Arc.axis_of_failure hn
  exact (h F.design).false F.extension

end TomarPencil
