import MathProofs.TomarPencil.MixedHubs

/-! Across a rotation, the singleton labels must still occur at arms.
A pair of classes selected by the same spread differs in all four
labels. These statements use the original symbols of the design. -/
namespace TomarPencil.TD.Skeleton.Selection
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
  {S : T.Skeleton} {U : Finset P} {D : Finset (Finset P)} {o : P}
  {Q : S.Selection U D o} {x e b f : P} {F : Finset (Finset L)}

namespace Layout
variable (B : Q.Layout)

theorem contains_singleton (q : Q.Mixed) {u : P}
    (j : T.freq Q.rows u = 1) :
    ∃ i, (u ∈ U → u = (B.cell i).y) ∧ (u ∈ S.extra → u = (B.cell i).c) := by
  obtain ⟨l,h⟩ := card_pos.mp (show 0 < (T.fiber Q.rows u).card from lt_of_lt_of_eq Nat.one_pos j.symm)
  obtain ⟨r,s⟩ := mem_filter.mp h
  have m := Q.subset_rows r
  rw [← B.covers q] at r
  obtain ⟨i,_,t⟩ := mem_biUnion.mp r
  let C := B.cell i
  have ne {a : P} (d : T.freq Q.rows a = 2) : u ≠ a := by rintro rfl; omega
  have common (a) (w : a ∈ U) (g : a ∈ T.symbols l) (k : u ∈ U) :=
    same_symbol m (mem_erase.mp Q.quad.u).2 k w s g
  have extra (a) (w : a ∈ S.extra) (g : a ∈ T.symbols l) (k : u ∈ S.extra) :=
    same_symbol m S.column k w s g
  change l ∈ C.triple at t
  simp only [Corner.triple,mem_insert,mem_singleton] at t
  refine ⟨i,?_,?_⟩
  · intro k
    rcases t with rfl|rfl|rfl
    · exact (ne C.dx (common _ C.common C.hx k)).elim
    · exact (ne C.dx (common _ C.common C.lx k)).elim
    exact common _ C.other C.ry k
  intro k
  rcases t with rfl|rfl|rfl
  · exact (ne C.de (extra _ C.extra C.he k)).elim
  · exact extra _ C.simple C.lc k
  exact (ne C.de (extra _ C.extra C.re k)).elim

end Layout

namespace Corner
variable (A : Q.Corner x e) (B : Q.turn.Corner b f)

theorem latin : (x = b → e ≠ f ∧ A.c ≠ B.c) ∧ (e = f → x ≠ b ∧ A.y ≠ B.y) := by
  obtain ⟨n,u⟩ := mem_erase.mp Q.quad.u
  have unique {l m : L} {p q : P} (a : l ∈ Q.rows) (b : m ∈ Q.turn.rows)
      (i : p ∈ U) (j : q ∈ S.extra) (c : p ∈ T.symbols l) (d : q ∈ T.symbols l)
      (g : p ∈ T.symbols m) (h : q ∈ T.symbols m) : False := by
    have z := (T.orthogonal _ u _ S.column n _ i _ j).unique
      ⟨Q.subset_rows a,c,d⟩ ⟨Q.turn.subset_rows b,g,h⟩
    exact disjoint_left.mp Q.turn_disjoint a (z.symm ▸ b)
  constructor
  · rintro rfl
    exact ⟨A.turn_ne B,fun k => unique A.lt B.lt A.common A.simple A.lx A.lc B.lx (k.symm ▸ B.lc)⟩
  rintro rfl
  exact ⟨fun k => unique A.h B.h A.common A.extra A.hx A.he (k.symm ▸ B.hx) B.he,
    fun k => unique A.rt B.rt A.other A.extra A.ry A.re (k.symm ▸ B.ry) B.re⟩

theorem apart_labels {R : Finset L} (r : R ∈ S.candidates) (a : A.Lft ∈ R)
    (d : A.Rgt ∈ R) (i : B.Lft ∈ R) (j : B.Rgt ∈ R) :
    x ≠ b ∧ e ≠ f ∧ A.c ≠ B.c ∧ A.y ≠ B.y := by
  have ne {l m : L} (u : l ∈ Q.rows) (v : m ∈ Q.turn.rows) (p : l ∈ R) (q : m ∈ R) :
      ∀ V, V ∉ T.agreements l m := by
    have z : l ≠ m := fun eq => disjoint_left.mp Q.turn_disjoint u (eq.symm ▸ v)
    have t := (mem_filter.mp r).2.2
      (TD.pair_iff.mpr ⟨mem_union_left _ p,mem_union_left _ q,z⟩)
    have empty := card_eq_zero.mp ((S.target_iff (Q.subset_rows u) (Q.turn.subset_rows v)).mp t)
    rw [empty]
    exact fun _ => notMem_empty _
  have l := ne A.lt B.lt a i
  have w := ne A.rt B.rt d j
  have h := (mem_erase.mp Q.quad.u).2
  exact ⟨fun k => l _ (agree_col h A.common A.lx (k.symm ▸ B.lx)),
    fun k => w _ (agree_col S.column A.extra A.re (k.symm ▸ B.re)),
    fun k => l _ (agree_col S.column A.simple A.lc (k.symm ▸ B.lc)),
    fun k => w _ (agree_col h A.other A.ry (k.symm ▸ B.ry))⟩

end Corner
end TomarPencil.TD.Skeleton.Selection
