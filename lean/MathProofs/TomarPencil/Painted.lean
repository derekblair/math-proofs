import MathProofs.TomarPencil.AffineLines

/-! A TD(4,3) marks twelve points. On a transversal block the number
of marks is one or four, and in particular is always one modulo three. -/
namespace TomarPencil.TD.Skeleton
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
variable (S : T.Skeleton) {U Y : Finset P} {l : L} {x : P}

omit [DecidableEq L] in
theorem row_line (hl : l ∈ T.rows) : l ∈ S.lines := by
  have t := hl
  rw [S.trans] at t
  exact (mem_filter.mp t).1

omit [DecidableEq L] in
theorem paint_col (hx : x ∈ S.painted Y) : ∃! U, U ∈ S.cols ∧ x ∈ U := by
  obtain ⟨U,u,n,i⟩ := S.column_of (mem_inter.mp hx).1
  exact ⟨U,⟨mem_erase.mpr ⟨n,u⟩,i⟩,
    fun _ v => T.separate _ (mem_erase.mp v.1).2 _ u _ v.2 i⟩

omit [DecidableEq L] in
theorem paint_size (A : T.Subarray S.extra Y) : (S.painted Y).card = 12 := by
  have f (U) (hu : U ∈ S.cols) : (id U ∩ S.painted Y).card = 3 := by
    rw [id,painted,← inter_assoc,inter_eq_left.mpr (S.subset hu)]
    exact A.three _ (mem_erase.mp hu).2 (mem_erase.mp hu).1
  have t := sum_hits S.cols id (S.painted Y) 3 (fun _ hx => S.paint_col hx) f
  rw [S.cols_card] at t
  exact t.symm

omit [DecidableEq L] in
theorem symbol_fiber (hx : x ∈ S.painted Y) : degree T.rows S.block x = 9 := by
  obtain ⟨U,⟨hu,i⟩,_⟩ := S.paint_col hx
  have k := (mem_sdiff.mp (mem_inter.mp hx).1).1
  let H := T.rows.filter fun l => x ∈ S.block l
  have f (z) (hz : z ∈ S.extra) : ∃! l, l ∈ H ∧ z ∈ T.symbols l := by
    obtain ⟨l,⟨hl,b,c⟩,j⟩ := T.orthogonal _ (mem_erase.mp hu).2 _ S.column
      (mem_erase.mp hu).1 _ i _ hz
    refine ⟨l,⟨mem_filter.mpr ⟨hl,by rw [S.trace _ hl]; exact mem_inter.mpr ⟨b,k⟩⟩,c⟩,?_⟩
    rintro m ⟨hm,t⟩
    obtain ⟨s,u⟩ := mem_filter.mp hm
    rw [S.trace _ s] at u
    exact j _ ⟨s,(mem_inter.mp u).1,t⟩
  have t := sum_hits H T.symbols S.extra 1 f
    (fun _ h => T.one _ (mem_filter.mp h).1 _ S.column)
  rw [mul_one,T.nine _ S.column] at t
  exact t

variable (A : T.Subarray S.extra Y)

omit [DecidableEq L] in
theorem full_row (hl : l ∈ A.rows) : S.weight Y l = 4 := by
  have r := A.sub hl
  have n := r
  rw [S.trans] at n
  have s : S.block l ⊆ S.painted Y := by
    intro x hx
    have b := mem_sdiff.mpr ⟨(S.four _ (S.row_line r)).2 hx,
      disjoint_left.mp (mem_filter.mp n).2 hx⟩
    obtain ⟨U,hu,ne,i⟩ := S.column_of b
    rw [S.trace _ r] at hx
    exact mem_inter.mpr ⟨b,A.restrict _ hl _ hu ne (mem_inter.mpr ⟨(mem_inter.mp hx).1,i⟩)⟩
  rw [weight,inter_eq_left.mpr s,(S.four _ (S.row_line r)).1]

omit [DecidableEq L] in
theorem partial_row (hl : l ∈ T.rows) (n : l ∉ A.rows) : S.weight Y l ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨a,b⟩ := mem_inter.mp hx
  obtain ⟨c,d⟩ := mem_inter.mp hy
  obtain ⟨U,⟨hu,i⟩,_⟩ := S.paint_col b
  obtain ⟨V,⟨hv,j⟩,_⟩ := S.paint_col d
  obtain ⟨nu,u⟩ := mem_erase.mp hu
  obtain ⟨nv,v⟩ := mem_erase.mp hv
  by_cases e : U = V
  · subst V
    exact card_le_one.mp (le_of_eq (S.row_hit hl u nu)) _
      (mem_inter.mpr ⟨a,i⟩) _ (mem_inter.mpr ⟨c,j⟩)
  obtain ⟨m,⟨hm,s,t⟩,_⟩ := A.pairs _ u nu _ v nv e _ (mem_inter.mpr ⟨i,(mem_inter.mp b).2⟩)
    _ (mem_inter.mpr ⟨j,(mem_inter.mp d).2⟩)
  rw [S.trace _ hl] at a c
  have eq := (T.orthogonal _ u _ v e _ i _ j).unique ⟨A.sub hm,s,t⟩
    ⟨hl,(mem_inter.mp a).1,(mem_inter.mp c).1⟩
  exact (n (eq ▸ hm)).elim

include A in
theorem row_mod (hl : l ∈ T.rows) : S.weight Y l % 3 = 1 := by
  by_cases e : l ∈ A.rows
  · rw [S.full_row A e]; decide
  have f := count_reverse T.rows S.block (S.painted Y)
  rw [sum_congr rfl (fun _ hx => S.symbol_fiber hx),sum_const,S.paint_size A,smul_eq_mul] at f
  have s := sum_sdiff (f := S.weight Y) A.sub
  rw [sum_congr (s₁ := A.rows) rfl (fun _ h => S.full_row A h),sum_const,A.nine,
    smul_eq_mul,show ∑ i ∈ T.rows, S.weight Y i = 12 * 9 from f.symm] at s
  have t : S.weight Y l = 1 := by
    by_contra n
    have w := sum_lt_sum (s := T.rows \ A.rows) (fun _ h =>
      S.partial_row A (mem_sdiff.mp h).1 (mem_sdiff.mp h).2)
      ⟨l,mem_sdiff.mpr ⟨hl,e⟩,lt_of_le_of_ne (S.partial_row A hl e) n⟩
    rw [sum_const,card_sdiff_of_subset A.sub,T.count,A.nine,smul_eq_mul] at w
    omega
  rw [t]; decide

end TomarPencil.TD.Skeleton
