import MathProofs.TomarPencil.Corners

/-! The three corners partition the nine rows. Translating around
the three rotations recovers all pairs of common and fifth doubles. -/
namespace TomarPencil.TD.Skeleton.Selection
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
  {S : T.Skeleton} {U V W X Y Z : Finset P} {D : Finset (Finset P)} {o x y : P}
  (Q : S.Selection U D o) {l m : L}

def heavy := (U \ Q.I).filter fun x => T.freq Q.rows x = 2

theorem heavy_card (m : Q.Mixed) : Q.heavy.card = 3 := by
  have eq : Q.heavy = (U \ Q.I).filter fun x => ¬ T.freq Q.rows x = 1 := by
    apply filter_congr
    intro x i
    have := m.1 x i
    omega
  have t := card_filter_add_card_filter_not (s := U \ Q.I) (fun x => T.freq Q.rows x = 1)
  rw [Q.common_size,m.2.1,← eq] at t
  omega

theorem heavy_turn : Q.turn.heavy = Q.heavy := by
  have eq : U \ Q.turn.I = U \ Q.I := by
    have s := Q.shared Q.j
    change U \ Q.J = _
    ext x
    have h : x ∈ U ∩ Q.I ↔ x ∈ U ∩ Q.J := by rw [s]
    simp only [mem_inter,mem_sdiff] at h ⊢
    tauto
  rw [heavy,heavy,eq]
  refine filter_congr fun x i => ?_
  rw [Q.turn_freq (.inl (mem_sdiff.mp i).1)]

theorem doubles_turn : Q.turn.doubles = Q.doubles := by
  refine filter_congr fun x i => ?_
  rw [Q.turn_freq (.inr i)]

namespace Corner
variable {Q : S.Selection U D o} {e f : P}
  (A : Q.Corner x e) (B : Q.Corner y f)

def triple := ({A.H,A.Lft,A.Rgt} : Finset L)

theorem sub : A.triple ⊆ Q.rows :=
  insert_subset A.h (insert_subset A.lt (singleton_subset_iff.mpr A.rt))

theorem size : A.triple.card = 3 := by
  have ne : A.Lft ≠ A.Rgt := by
    intro k
    exact Q.no_agreement A.lt A.rt A.edge
      (agree_col S.column A.simple A.lc (k ▸ A.lc))
  simp [triple,A.left_ne.symm,A.right_ne.symm,ne]

theorem separates (n : x ≠ y) : Disjoint A.triple B.triple := by
  have u := (mem_erase.mp Q.quad.u).2
  have diff {l m : L} (r : l ∈ Q.rows) (p : x ∈ T.symbols l) (q : y ∈ T.symbols m) : l ≠ m :=
    fun h => n (same_symbol (Q.subset_rows r) u A.common B.common p (h.symm ▸ q))
  have cross {l m : L} {x y : P} (r : l ∈ Q.rows) (i : x ∈ U) (j : y ∈ U)
      (p : x ∈ T.symbols l) (q : y ∈ T.symbols m)
      (d : T.freq Q.rows x = 2) (s : T.freq Q.rows y = 1) : l ≠ m := by
    intro h
    have k := same_symbol (Q.subset_rows r) u i j p (h.symm ▸ q)
    rw [k,s] at d
    contradiction
  have rne : A.Rgt ≠ B.Rgt := by
    intro k
    have z := same_symbol (Q.subset_rows A.rt) S.column A.extra B.extra A.re (k.symm ▸ B.re)
    subst f
    exact diff A.h A.hx B.hx (A.hub_of_extra B)
  apply disjoint_left.mpr
  intro l i j
  simp only [triple,mem_insert,mem_singleton] at i j
  have h₁ := diff A.h A.hx B.hx
  have h₂ := diff A.h A.hx B.lx
  have h₃ := diff A.lt A.lx B.hx
  have h₄ := diff A.lt A.lx B.lx
  have h₅ := cross A.h A.common B.other A.hx B.ry A.dx B.sy
  have h₆ := cross A.lt A.common B.other A.lx B.ry A.dx B.sy
  have h₇ := cross B.h B.common A.other B.hx A.ry B.dx A.sy
  have h₈ := cross B.lt B.common A.other B.lx A.ry B.dx A.sy
  grind

include A in
theorem turn_ne {u} (C : Q.turn.Corner x u) : e ≠ u := by
  intro ne
  subst u
  obtain ⟨n,v⟩ := mem_erase.mp Q.quad.u
  have eq := (T.orthogonal _ v _ S.column n _ A.common _ A.extra).unique
    ⟨Q.subset_rows A.h,A.hx,A.he⟩ ⟨Q.turn.subset_rows C.h,C.hx,C.he⟩
  exact disjoint_left.mp Q.turn_disjoint A.h (eq.symm ▸ C.h)

end Corner

structure Layout where
  name : ↥Q.heavy → P
  cell : ∀ x : ↥Q.heavy, Q.Corner x.val (name x)

theorem has_layout (h : Q.Matching) : Nonempty Q.Layout := by
  classical
  have f (x : ↥Q.heavy) := Q.corner_at h (mem_sdiff.mp (mem_filter.mp x.property).1).1
    (mem_filter.mp x.property).2
  exact ⟨⟨fun x => (f x).choose,fun x => (f x).choose_spec.some⟩⟩

namespace Layout
variable {Q : S.Selection U D o} (Dg : Q.Layout)

theorem covers (m : Q.Mixed) : (univ.biUnion fun x => (Dg.cell x).triple) = Q.rows := by
  have dis : (↑(univ : Finset ↥Q.heavy) : Set ↥Q.heavy).PairwiseDisjoint
      (fun x => (Dg.cell x).triple) :=
    fun i _ j _ h => (Dg.cell i).separates (Dg.cell j) (fun e => h (Subtype.ext e))
  refine eq_of_subset_of_card_le (biUnion_subset.mpr fun x _ => (Dg.cell x).sub) ?_
  rw [Q.nine,card_biUnion dis,sum_congr rfl (fun x _ => (Dg.cell x).size),
    sum_const,card_univ,Fintype.card_coe,Q.heavy_card m]
  decide

theorem names (m : Q.Mixed) : univ.image Dg.name = Q.doubles := by
  have inj : Function.Injective Dg.name := by
    intro x y h
    have k : Q.Corner y.val (Dg.name x) := h.symm ▸ Dg.cell y
    have eq := (Dg.cell x).hub_of_extra k
    exact Subtype.ext (same_symbol (Q.subset_rows (Dg.cell x).h)
      (mem_erase.mp Q.quad.u).2 (Dg.cell x).common k.common
      (Dg.cell x).hx (eq.symm ▸ k.hx))
  refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ =>
    mem_filter.mpr ⟨(Dg.cell i).extra,(Dg.cell i).de⟩) ?_
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,Q.heavy_card m,m.2.2]

end Layout
end TomarPencil.TD.Skeleton.Selection
