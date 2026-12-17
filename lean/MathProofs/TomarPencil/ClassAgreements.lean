import MathProofs.TomarPencil.MixedDiagonal

/-! The side tests of a numerical panel have an intrinsic description.
Two different rows in a class never meet on a side. Two rows from
different classes have exactly one side in common. -/
namespace TomarPencil.TD.Skeleton.Selection.Corner
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
  {S : T.Skeleton} {U : Finset P} {D : Finset (Finset P)} {o : P}
  {Q : S.Selection U D o} {x e b f : P} {l m : L} (A : Q.Corner x e) (B : Q.Corner b f)

theorem far_in (i : l ∈ A.triple) (j : m ∈ A.triple) (ne : l ≠ m) : Q.Far l m := by
  have g := Q.far_of_target A.lt A.rt A.edge
  simp only [triple,mem_insert,mem_singleton] at i j
  rcases i with rfl|rfl|rfl <;> rcases j with rfl|rfl|rfl <;>
    first | exact (ne rfl).elim | exact A.far_left | exact A.far_right | exact g |
      exact Q.far_symm A.far_left | exact Q.far_symm A.far_right | exact Q.far_symm g

theorem different_classes (i : l ∈ A.triple) (j : m ∈ B.triple) (ne : x ≠ b) :
    ∃! V, V ∈ Q.sides ∧ V ∈ T.agreements l m := by
  have u := A.sub i
  have v := B.sub j
  have diff (n) (k : n ∈ A.triple) : n ≠ m :=
    fun eq => disjoint_left.mp (A.separates B ne) k (eq.symm ▸ j)
  have one := card_le_one.mp (agreements_le (Q.subset_rows u) (Q.subset_rows v) (diff _ i))
  suffices ∃ V ∈ Q.sides, V ∈ T.agreements l m by
    obtain ⟨V,c,h⟩ := this
    exact ⟨V,⟨c,h⟩,fun _ r => one _ r.2 _ h⟩
  by_contra! bad
  have far (n) (k : n ∈ A.triple) : Q.Far n m := by
    by_cases eq : l = n
    · exact eq ▸ bad
    exact Q.far_trans u (A.sub k) v (A.far_in i k eq) bad (diff _ k)
  have c : Q.V ∈ Q.sides := by simp [sides]
  obtain ⟨z,a,t⟩ := (touches (Q.subset_rows v) Q.quad.v).mpr (Q.mem_rows.mp v).2.2.1
  have avoid (n) (k : n ∈ A.triple) (s : z ∈ T.symbols n) : False :=
    far n k _ c (agree_col (mem_erase.mp Q.quad.v).2 (mem_inter.mp a).1 s t)
  have own := A.third_value c Q.i (fun _ h => (Q.mem_rows.mp h).2.2.1) z a
  rcases own with h|h|h
  · exact avoid A.H (by simp [triple]) h
  · exact avoid A.Lft (by simp [triple]) h
  exact avoid A.Rgt (by simp [triple]) h

end TomarPencil.TD.Skeleton.Selection.Corner
