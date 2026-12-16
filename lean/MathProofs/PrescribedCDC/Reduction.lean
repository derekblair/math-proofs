import MathProofs.PrescribedCDC.Orbits
import Mathlib.Algebra.BigOperators.Pi

/-!
# Removing universal cases from the test

The seed and the preservation of richness require no search. For an
ordered pair of representatives we can compare sizes before relabelling.
If their total exceeds 256, every relative order succeeds for both tests.
-/

namespace MarkedTreeCut.FivePalette
open Finset

theorem Row.act_leaf (i : Marks) (e : Rename) : (leaf i).act e = leaf (e i) := by
  have pt : rename e (projection (pointFlux i sA)) = projection (pointFlux (e i) sA) := by
    have h : ∑ j, pointFlux i sA j = sA := by simp [pointFlux]
    unfold rename
    rw [recover_project h]
    apply congrArg projection
    funext j
    simp [pointFlux,Equiv.symm_apply_eq]
  simp only [act,leaf,image_singleton,pt,Function.comp_apply]

theorem seeded {D : List Row} (h : Row.leaf 4 ∈ D) (i : Marks) :
    Represents D (Row.leaf i) := by
  refine ⟨_,h,Equiv.swap i 4,?_⟩
  rw [Row.act_leaf,Equiv.swap_apply_right]
  exact ⟨rfl,fun _ => le_rfl⟩

/-- The hidden fifth entry of one coordinate has prescribed parity. -/
def component (e : Rename) (t : Bit) (u : Nibble) : Nibble :=
  fun i => Fin.snoc (α := fun _ : Fin 5 => Bit) u (t - ∑ j, u j) (e.symm i.castSucc)

theorem rename_coords (e : Rename) (u v : Nibble) :
    rename e (coords u v) = coords (component e 0 u) (component e 1 v) := by
  have h (j : Fin 5) :
      recover (coords u v) j =
        (Fin.snoc (α := fun _ : Fin 5 => Bit) u (0 - ∑ k, u k) j, Fin.snoc (α := fun _ : Fin 5 => Bit) v (1 - ∑ k, v k) j) := by
    change Fin.snoc (α := fun _ : Fin 5 => Color) (coords u v) (sA - ∑ k, coords u v k) j = _
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      apply Prod.ext <;> simp only [Prod.fst_sub,Prod.snd_sub,sA,coords,Prod.fst_sum,Prod.snd_sum]
    | cast k => simp only [Fin.snoc_castSucc,coords]
  exact funext fun i => h (e.symm i.castSucc)

theorem component_onto (e : Rename) :
    Function.Surjective (component e 0) ∧ Function.Surjective (component e 1) := by
  have both (u v : Nibble) : ∃ p q, component e 0 p = u ∧ component e 1 q = v := by
    obtain ⟨x,hx⟩ := rename_onto e (coords u v)
    rw [← coords_parts x,rename_coords] at hx
    exact ⟨_,_,congrArg pvec hx,congrArg vvec hx⟩
  exact ⟨fun u => (both u 0).elim fun p hp => ⟨p,hp.choose_spec.1⟩,
    fun v => (both 0 v).elim fun _ hp => ⟨_,hp.choose_spec.2⟩⟩

theorem Row.Rich.act {a : Row} (h : a.Rich) (e : Rename) : (a.act e).Rich := by
  rcases h with ⟨v,hv⟩ | ⟨u,hu⟩
  · left
    refine ⟨component e 1 v,fun t => ?_⟩
    obtain ⟨w,rfl⟩ := (component_onto e).1 t
    exact mem_image.mpr ⟨_,hv w,rename_coords e w v⟩
  · right
    refine ⟨component e 0 u,fun t => ?_⟩
    obtain ⟨w,rfl⟩ := (component_onto e).2 t
    exact mem_image.mpr ⟨_,hu w,rename_coords e u w⟩

theorem Row.act_rich (a : Row) (e : Rename) : (a.act e).Rich ↔ a.Rich := by
  refine ⟨fun h => ?_,fun h => h.act e⟩
  simpa only [act_inv] using h.act e.symm

theorem grid_card : Fintype.card Point = 256 := by
  simp only [Point,Color,Bit,Fintype.card_fun,Fintype.card_prod,ZMod.card,Fintype.card_fin]
  rfl

theorem dense_inter {X Y : Finset Point} (h : 256 < X.card + Y.card) : ∃ p ∈ X, p ∈ Y := by
  by_contra no
  have dis : Disjoint X Y := disjoint_left.mpr fun p hp hq => no ⟨p,hp,hq⟩
  have le := card_le_univ (X ∪ Y)
  rw [card_union_of_disjoint dis,grid_card] at le
  exact h.not_ge le

theorem dense_join {X Y : Finset Point} (h : 256 < X.card + Y.card) : joinPoints X Y = univ := by
  apply eq_univ_of_forall
  intro z
  have il : Function.Injective (map4 Lmap) :=
    fun _ _ eq => funext fun i => l_inj (congrFun eq i)
  have ir : Function.Injective (fun p => z - map4 Rmap p) := by
    intro x y eq
    have eq' : map4 Rmap x = map4 Rmap y := sub_right_injective eq
    exact funext fun i => r_inj (congrFun eq' i)
  rw [← card_image_of_injective X il,← card_image_of_injective Y ir] at h
  obtain ⟨p,hx,hy⟩ := dense_inter h
  obtain ⟨x,hxx,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hyy,he⟩ := mem_image.mp hy
  exact mem_union_left _ (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hxx,hyy⟩,
    (eq_sub_iff_add_eq.mp he.symm)⟩)

def SparseTests (D : List Row) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, a.points.card + b.points.card ≤ 256 →
    ∀ e : Rename, PairTest D a (b.act e)

instance (D : List Row) : Decidable (SparseTests D) := by unfold SparseTests; infer_instance

theorem SparseTests.sufficient {D : List Row} (ok : SparseTests D) (h : Row.leaf 4 ∈ D) :
    Relative D := by
  apply (tests_iff D).mp
  refine ⟨seeded h,fun a _ e => a.act_rich e,?_⟩
  intro a ha b hb e
  by_cases s : a.points.card + b.points.card ≤ 256
  · exact ok a ha b hb s e
  · have big : 256 < a.points.card + (b.act e).points.card := by
      rw [Row.act_card]
      exact Nat.lt_of_not_ge s
    exact ⟨fun _ _ => .inl (dense_join big),fun _ => .inl (dense_inter big)⟩

/-- Each row or column in the grid has sixteen points. -/
theorem nibble_card : Fintype.card Nibble = 16 := by
  simp only [Nibble,Bit,Fintype.card_fun,ZMod.card,Fintype.card_fin]
  rfl

theorem Row.Rich.sixteen {a : Row} (h : a.Rich) : 16 ≤ a.points.card := by
  have enough (f : Nibble → Point) (inj : Function.Injective f)
      (inside : ∀ u, f u ∈ a.points) : 16 ≤ a.points.card := by
    have sub : univ.image f ⊆ a.points := by
      intro p hp
      obtain ⟨u,_,rfl⟩ := mem_image.mp hp
      exact inside u
    simpa only [card_image_of_injective _ inj,card_univ,nibble_card] using card_le_card sub
  rcases h with ⟨v,hv⟩ | ⟨u,hu⟩
  · exact enough (fun t => coords t v) (fun _ _ h => congrArg pvec h) hv
  · exact enough (coords u) (fun _ _ h => congrArg vvec h) hu

theorem Row.thin_card {a : Row} (h : ¬a.Rich) : a.points.card ≤ 240 := by
  classical
  have hole (u : Nibble) : ∃ v, coords u v ∉ a.points := by
    by_contra! none
    exact h (.inr ⟨u,none⟩)
  let f (u : Nibble) := coords u (hole u).choose
  have inj : Function.Injective f := fun _ _ eq => congrArg pvec eq
  have dis : Disjoint (univ.image f) a.points := by
    apply disjoint_left.mpr
    intro p hp
    obtain ⟨u,_,rfl⟩ := mem_image.mp hp
    exact (hole u).choose_spec
  have le := card_le_univ (univ.image f ∪ a.points)
  rw [card_union_of_disjoint dis,card_image_of_injective _ inj,card_univ,nibble_card,grid_card] at le
  omega

def Separated (m n : ℕ) : Prop := (m ≤ 8 ∧ 248 ≤ n) ∨ (n ≤ 8 ∧ 248 ≤ m)

instance (m n : ℕ) : Decidable (Separated m n) := by unfold Separated; infer_instance

theorem gap_of_sizes {a b : Row} (x : a.points.card ≤ 8) (y : 248 ≤ b.points.card) :
    a.Gap b := by
  refine ⟨fun ha => ?_,?_,x,y⟩
  · have := ha.sixteen
    omega
  · by_contra thin
    have := Row.thin_card thin
    omega

/-- All pairs in the numerical gap are safe without testing intersections,
cut bounds or membership of a join. This includes every exceptional
disjoint pair found by the external replay. -/
theorem separated_pair (D : List Row) {a b : Row}
    (s : Separated a.points.card b.points.card) : PairTest D a b := by
  rcases s with ⟨x,y⟩ | ⟨x,y⟩
  · have g := gap_of_sizes x y
    exact ⟨fun _ h => (h g.2.1).elim,fun _ => .inr (.inl g)⟩
  · have g := gap_of_sizes x y
    exact ⟨fun h _ => (h g.2.1).elim,fun _ => .inr (.inr g)⟩

end MarkedTreeCut.FivePalette
