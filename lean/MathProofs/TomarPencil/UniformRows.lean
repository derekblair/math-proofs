import MathProofs.TomarPencil.UniformFrame
import MathProofs.TomarPencil.UniformTest

/-! Construct all 81 rows, with one law per cell, using common
coordinates on each column. -/
namespace TomarPencil.Uniform
open Finset Mixed
open TD.Skeleton
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L} {S : T.Skeleton}
  {U V W X Y : Finset P} {D : Finset (Finset P)} {o x y : P} {l m : L}
  {Q : S.Selection U D o} {R : Finset L}
variable {d : Directions S}

theorem Frame.digits (p : Frame Q d) (h : AllAligned S U D o) (z : Cell)
    (A : T.Subarray S.extra (labels Q z)) (a : l ∈ A.rows) (c : Col) :
    ∃ j : Ix, (p.chart c).point (form c z,j) ∈ T.symbols l := by
  have v := (columns Q).mem c
  obtain ⟨x,i,k⟩ := TD.symbol_in (A.sub a) (mem_erase.mp v).2
  have r := A.restrict _ a _ (mem_erase.mp v).2 (mem_erase.mp v).1 (mem_inter.mpr ⟨k,i⟩)
  have w := mem_inter.mpr ⟨i,r⟩
  rw [grid h Q,← p.aligned] at w
  obtain ⟨t,rfl⟩ := (p.chart c).onto v i
  have e : t.1 = form c z := (p.chart c).unique 0
    ((S.through v (d.mem 0) i).unique ⟨(p.chart c).member _ _,(p.chart c).hit 0 t⟩
      ⟨(p.chart c).member _ _,(mem_inter.mp w).2⟩)
  exact ⟨t.2,by rw [← e]; exact k⟩

theorem Frame.cell (p : Frame Q d) (h : AllAligned S U D o) (z : Cell) :
    ∃ g : Cell → L, ∃ f : Law, (∀ t, g t ∈ T.rows) ∧
      ∀ c t, (p.chart c).point (form c z,f.digit c t) ∈ T.symbols (g t) := by
  obtain ⟨A⟩ := (small h Q z).1
  have ex (c : Col) (l : L) : ∃ j, l ∈ A.rows →
      (p.chart c).point (form c z,j) ∈ T.symbols l := by
    by_cases a : l ∈ A.rows
    · obtain ⟨j,k⟩ := p.digits h z A a c
      exact ⟨j,fun _ => k⟩
    exact ⟨0,fun k => (a k).elim⟩
  choose r k using ex
  let f : Net A.rows := ⟨r,by
    intro c b n l a m i e t
    have u := (mem_erase.mp ((columns Q).mem c)).2
    have v := (mem_erase.mp ((columns Q).mem b)).2
    exact (T.orthogonal _ u _ v (fun eq => n ((columns Q).inj eq)) _
      ((p.chart c).inside (form c z,r c l)) _ ((p.chart b).inside (form b z,r b l))).unique
      ⟨A.sub a,k _ _ a,k _ _ a⟩ ⟨A.sub i,by rw [e]; exact k _ _ i,by rw [t]; exact k _ _ i⟩⟩
  obtain ⟨g,w,s,j⟩ := f.read A.nine
  refine ⟨g,w,fun t => A.sub (s t),fun c t => ?_⟩
  rw [← j]
  exact k _ _ (s _)

structure Model (S : T.Skeleton) where
  C : Columns S
  dir : Directions S
  plane : ∀ c, Plane dir (C.col c)
  B : Table
  E : Fifth
  row : Row → L
  mem : ∀ r, row r ∈ T.rows
  symbol : ∀ r c, (plane c).point (entry B c r) ∈ T.symbols (row r)
  extra : Cell → P
  fixed : ∀ r, extra (E r) ∈ T.symbols (row r)
  inside : ∀ i, extra i ∈ S.extra
  distinct : Function.Injective extra

omit [DecidableEq L] in
theorem fifth (S : T.Skeleton) (row : Row → L) (m : ∀ r, row r ∈ T.rows) :
    ∃ E : Fifth, ∃ a : Cell → P, (∀ r, a (E r) ∈ T.symbols (row r)) ∧
      (∀ i, a i ∈ S.extra) ∧ Function.Injective a := by
  let t := (equivFinOfCardEq (T.nine _ S.column)).symm
  let b := equivFinOfCardEq (show (univ : Finset Cell).card = 9 by decide)
  let a (i : Cell) := (t (b ⟨i,mem_univ _⟩)).val
  have e (r) : ∃ i, a i ∈ T.symbols (row r) := by
    obtain ⟨x,h,k⟩ := TD.symbol_in (m r) S.column
    obtain ⟨i,w⟩ := (b.trans t).surjective ⟨x,h⟩
    exact ⟨i.val,show ((b.trans t) i).val ∈ T.symbols (row r) by rw [w]; exact k⟩
  choose E s using e
  exact ⟨E,a,s,fun _ => (t _).property,fun i j p => congrArg Subtype.val
    ((b.trans t).injective (a₁ := ⟨i,mem_univ _⟩) (a₂ := ⟨j,mem_univ _⟩) (Subtype.ext p))⟩

theorem model (p : T.Pieces S.extra U D) (a : o ∈ S.axisPts)
    (lines : ∀ Y ∈ D, ∀ V ∈ S.cols, S.Straight Y V o) (h : AllAligned S U D o) :
    Nonempty (Model S) := by
  obtain ⟨Q⟩ := selection p lines
  obtain ⟨d,k⟩ := directions a
  obtain ⟨f⟩ := frame h Q k
  choose r B m s using f.cell h
  let row (x : Row) := r x.1 x.2
  have t (x) : row x ∈ T.rows := m _ _
  obtain ⟨E,b,g,i,j⟩ := fifth S row t
  exact ⟨columns Q,d,f.chart,B,E,row,t,fun x c => s _ c _,b,g,i,j⟩

end TomarPencil.Uniform
