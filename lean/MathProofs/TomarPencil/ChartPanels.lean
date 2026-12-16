import MathProofs.TomarPencil.ChartCodes
import MathProofs.TomarPencil.ChartTests

/-! A single comparison lemma for all nine panels. The side
permutation changes with the panel, as do the physical triples. -/
namespace TomarPencil.TD.Skeleton.Selection
open Finset TomarPencil.Mixed
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
  {S : T.Skeleton} {U : Finset P} {D : Finset (Finset P)} {o : P}
  {Q M : S.Selection U D o} {t : L} {F : Finset (Finset L)}


theorem panel_tests (Q : S.Selection U D o) {σ : Ix → Ix} (inj : Function.Injective σ)
    {Y : Ix → Finset P} (n : ∀ k, Numbering (Q.sideAt (σ k) ∩ Y k))
    {r a : Ix → Ix → ℕ} (m : Bool → Ix → L) (rows : ∀ b i, m b i ∈ T.rows)
    (codes : ∀ b k i, Code T (n k) (m b i) ((if b then a else r) k i))
    (different : ∀ b c i j, i ≠ j → ∃! V, V ∈ Q.sides ∧ V ∈ T.agreements (m b i) (m c j))
    (same : ∀ i, Q.Far (m false i) (m true i)) : Tests r a := by
  have iff (b c : Bool) (i j k : Ix) :
      (if b then a else r) k i = (if c then a else r) k j ↔
        Q.sideAt (σ k) ∈ T.agreements (m b i) (m c j) :=
    (codes b k i).iff (codes c k j)
      (mem_erase.mp (Q.side_col (Q.side_mem _)).1).2 (rows b i) (rows c j)
  have one (b c : Bool) (i j : Ix) (ne : i ≠ j) :
      ∃! k, (if b then a else r) k i = (if c then a else r) k j := by
    obtain ⟨V,⟨h,t⟩,u⟩ := different b c i j ne
    obtain ⟨y,rfl⟩ := Q.side_surj h
    obtain ⟨k,rfl⟩ := to3 inj y
    exact ⟨k,(iff b c i j k).mpr t,fun l eq =>
      inj (Q.side_inj (u _ ⟨Q.side_mem _,(iff b c i j l).mp eq⟩))⟩
  exact ⟨one false false,one true true,one false true,
    fun k i eq => same i _ (Q.side_mem _) ((iff false true i i k).mp eq),
    fun k i => (codes true k i).small⟩

theorem Strip.tests {N : Ix → S.Selection U D o} (A : Strip N) (k : Ix)
    (side : (N k).sides = Q.sides) {σ : Ix → Ix} (inj : Function.Injective σ)
    {Y : Ix → Finset P} (n : ∀ l, Numbering (Q.sideAt (σ l) ∩ Y l))
    {r a : Ix → Ix → ℕ} (u : ∀ l i, Code T (n l) (A.cell k i).Rgt (r l i))
    (v : ∀ l i, Code T (n l) (A.cell k i).Lft (a l i)) : Tests r a := by
  let m (b : Bool) (i) := if b then (A.cell k i).Lft else (A.cell k i).Rgt
  have mem (b i) : m b i ∈ (A.cell k i).triple := by cases b <;> simp [m,Corner.triple]
  refine panel_tests Q inj n m (fun b i => (N k).subset_rows ((A.cell k i).sub (mem b i))) ?_ ?_ ?_
  · intro b l i
    cases b
    · exact u l i
    exact v l i
  · intro b c i j ne
    rw [← side]
    exact (A.cell k i).different_classes (A.cell k j) (mem b i) (mem c j) (mt (@A.inj i j) ne)
  intro i V j h
  exact (N k).no_agreement (A.cell k i).lt (A.cell k i).rt (A.cell k i).edge (agree_symm h)

namespace Pairing
variable (B : Q.Pairing)

theorem first_tests (k : Ix) : Tests (B.r k) (B.aGrid k) :=
  B.left.tests k (Q.front_sides k) (σ := slot k) (Y := fun l => Q.markAt (diag k l))
    (fun i j => slot_right k i j) (fun l => (B.tile k l).num)
    (fun l => (B.tile k l).first) (fun l => (B.tile k l).atA)

theorem second_tests (l : Ix) : Tests (fun k => B.r k l) (B.bGrid l) :=
  B.right.tests l (Q.back_sides l) (σ := fun k => slot k l) (Y := fun k => Q.markAt (diag k l))
    (fun i j => slot_left l i j) (fun k => (B.tile k l).num)
    (fun k => (B.tile k l).second) (fun k => (B.tile k l).atB)

theorem normal : NormalGrid (cube B.r) :=
  normal_of B.first_tests B.second_tests (fun k l => (B.tile k l).pattern)

theorem first_side : TomarPencil.Mixed.Side (cube B.r) (cube B.aGrid) := side_of B.first_tests

theorem second_side : TomarPencil.Mixed.Side (cube B.r).transpose (cube B.bGrid) := by
  rw [trans_cube]
  exact side_of B.second_tests

end Pairing
end TomarPencil.TD.Skeleton.Selection
