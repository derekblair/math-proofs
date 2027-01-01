import MathProofs.HasseJump.PairProjectionStars

/-! # Projecting an arbitrary deletion of copies

Only the private edges and the edges representing covers need to be
present. Extra cross edges and deletions of just one copy are allowed.
-/

namespace HasseJump.PairProjection
open HasseTreedepth Finset PairGraph

variable {V : Type} [Fintype V] {r : V → V → Prop} [IsStrictOrder V r]
    {G : Node V → Node V → Prop} {A : Finset V} {B : Finset (Node V)}

theorem project_stars (sym : ∀ x y, G x y → G y x)
    (sub : ∀ x y, lifted r x y → G x y)
    (live : ∀ x, x ∉ A → ∀ b, (x,b) ∉ B)
    (forest : ForestAfter G B) (four : FourAfter G B) :
    ∃ D : StarDeletion (HasseAdj r) A, ∃ side, D.Uniform side := by
  classical
  have pair (x) (hx : x ∉ A) : surviving G B (x,true) (x,false) :=
    ⟨live x hx _,live x hx _,sub _ _ (copies_adj.mpr (.inr ⟨rfl,rfl,.inl rfl⟩))⟩
  let R := surviving (Covers r) A
  have cross {x y} (h : R x y) : surviving G B (x,false) (y,true) :=
    ⟨live x h.1 _,live y h.2.1 _,sub _ _ (copies_adj.mpr (.inl ⟨rfl,rfl,.inr h.2.2⟩))⟩
  have diff {x y} (h : R x y) : x ≠ y := by
    rintro rfl
    exact irrefl_of r _ h.2.2.1
  have flat (x y z) (a : R x y) (b : R y z) : False := by
    have zx : z ≠ x := by
      rintro rfl
      exact asymm_of r a.2.2.1 b.2.2.1
    let key (u : Node V) := (if u.1 = x then 0 else if u.1 = y then 2 else 4) +
      (if u.2 then 0 else 1 : ℕ)
    apply no_five sym forest four (pair x a.1) (cross a) (pair y b.1) (cross b)
      (pair z b.2.1) key <;> simp [key,(diff a).symm,(diff b).symm,zx]
  apply uniform_stars flat
  intro x y z w a b c
  by_cases xz : x = z
  · exact .inl xz
  by_cases yw : y = w
  · exact .inr yw
  have wx : w ≠ x := by
    rintro rfl
    exact flat z _ y c a
  have rev : surviving G B (y,true) (z,false) :=
    ⟨(cross b).2.1,(cross b).1,sym _ _ (cross b).2.2⟩
  let key (u : Node V) := (if u.1 = x then 0 else if u.1 = y then 2
    else if u.1 = z then 3 else 5) + (if u.2 then 0 else 1 : ℕ)
  exfalso
  apply no_five sym forest four (pair x a.1) (cross a) rev (cross c) (pair w c.2.1) key <;>
    simp [key,(diff a).symm,diff b,(diff c).symm,Ne.symm xz,Ne.symm yw,wx]

end HasseJump.PairProjection
