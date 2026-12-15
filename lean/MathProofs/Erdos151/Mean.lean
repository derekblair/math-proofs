import MathProofs.Erdos151.Core
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-! Seymour's sign argument on a minimal core. The explicit linear
map has one column per edge and one row per triangle. -/

noncomputable section
open Finset
open scoped Classical

namespace Erdos151

variable {V : Type*} [Fintype V] {G F : SimpleGraph V}

def signGraph (F A : SimpleGraph V) (w : V → V → ℚ)
    (sym : ∀ x y, w x y = w y x) : SimpleGraph V where
  Adj x y := F.Adj x y ∧ (0 < w x y ∨ A.Adj x y)
  symm := ⟨fun x y h => ⟨h.1.symm,h.2.imp (fun p => (sym x y) ▸ p) SimpleGraph.Adj.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def BalancedWeights (F : SimpleGraph V) (w : V → V → ℚ) : Prop :=
  ∀ ⦃x y z⦄, F.Adj x y → F.Adj x z → F.Adj y z → w x y + w x z + w y z = 0

theorem sign_free {A : SimpleGraph V} {w : V → V → ℚ}
    (sym : ∀ x y, w x y = w y x) (bal : BalancedWeights F w)
    (zero : ∀ ⦃x y⦄, A.Adj x y → w x y = 0) (tf : TriangleFreeOn A univ) :
    TriangleFreeOn (signGraph F A w sym) univ := by
  have nn {x y : V} (e : (signGraph F A w sym).Adj x y) : 0 ≤ w x y :=
    e.2.elim le_of_lt fun a => (zero a).ge
  intro x y z hx hy hz xy xz yz
  have sum := bal xy.1 xz.1 yz.1
  have a := nn xy
  have b := nn xz
  have c := nn yz
  exact tf hx hy hz (xy.2.resolve_left (by linarith))
    (xz.2.resolve_left (by linarith)) (yz.2.resolve_left (by linarith))

theorem Core.zero_weights (core : Core G F) {w : V → V → ℚ}
    (sym : ∀ x y, w x y = w y x) (bal : BalancedWeights F w)
    {x y : V} (e : F.Adj x y) : w x y = 0 := by
  by_contra nz
  let D : SimpleGraph V := {
    Adj := fun u v => F.Adj u v ∧ w u v = 0
    symm := ⟨fun u v p => ⟨p.1.symm,(sym v u).trans p.2⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have sub : D ≤ F := fun _ _ a => a.1
  obtain ⟨A,B,h⟩ := core.smaller sub e (fun p => nz p.2)
  let r := fun u v => -w u v
  have sym' : ∀ u v, r u v = r v u := fun u v => congrArg Neg.neg (sym u v)
  have bal' : BalancedWeights F r := by
    intro u v z uv uz vz
    dsimp [r]
    linarith [bal uv uz vz]
  apply core.2.1
  refine ⟨signGraph F A w sym,signGraph F B r sym',
    (fun _ _ p => p.1),(fun _ _ p => p.1),
    sign_free sym bal (fun _ _ a => (h.red a).2) h.redFree,
    sign_free sym' bal' (fun _ _ b => neg_eq_zero.mpr (h.blue b).2) h.blueFree,?_,?_⟩
  · intro u v hu hv uv
    rcases lt_trichotomy (w u v) 0 with neg | z | pos
    · exact Or.inr ⟨uv,Or.inl (neg_pos.mpr neg)⟩
    · exact (h.cover hu hv ⟨uv,z⟩).imp (fun a => ⟨uv,Or.inr a⟩) (fun b => ⟨uv,Or.inr b⟩)
    · exact Or.inl ⟨uv,Or.inl pos⟩
  · intro u v hu hv p q
    rcases p.2 with pos | a <;> rcases q.2 with neg | b
    · exact pos.not_ge (neg_pos.mp neg).le
    · exact pos.ne (h.blue b).2.symm
    · exact (neg_pos.mp neg).ne (h.red a).2
    · exact h.disjoint hu hv a b

section Ordered
variable [LinearOrder V]

def edgesAsc (F : SimpleGraph V) :=
  (univ : Finset (V × V)).filter fun p => p.1 < p.2 ∧ F.Adj p.1 p.2

def trianglesAsc (F : SimpleGraph V) :=
  (univ : Finset (V × V × V)).filter fun p => p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
    F.Adj p.1 p.2.1 ∧ F.Adj p.1 p.2.2 ∧ F.Adj p.2.1 p.2.2

def edgeWeight (w : edgesAsc F → ℚ) (x y : V) : ℚ :=
  if h : (min x y, max x y) ∈ edgesAsc F then w ⟨_,h⟩ else 0

theorem weight_sym (w : edgesAsc F → ℚ) (x y : V) : edgeWeight w x y = edgeWeight w y x := by
  unfold edgeWeight
  rw [min_comm x y, max_comm x y]

def triangleMap (F : SimpleGraph V) : (edgesAsc F → ℚ) →ₗ[ℚ] (trianglesAsc F → ℚ) where
  toFun w t := edgeWeight w t.val.1 t.val.2.1 + edgeWeight w t.val.1 t.val.2.2 +
    edgeWeight w t.val.2.1 t.val.2.2
  map_add' := by
    intro w z
    funext t
    simp only [Pi.add_apply,edgeWeight]
    split_ifs <;> abel
  map_smul' := by
    intro a w
    funext t
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,edgeWeight]
    split_ifs <;> simp [mul_add]

theorem triangle_balanced (w : edgesAsc F → ℚ) (eq : triangleMap F w = 0) :
    BalancedWeights F (edgeWeight w) := by
  have asc {x y z : V} (h : x < y) (k : y < z)
      (xy : F.Adj x y) (xz : F.Adj x z) (yz : F.Adj y z) :
      edgeWeight w x y + edgeWeight w x z + edgeWeight w y z = 0 :=
    congrFun eq ⟨(x,y,z),mem_filter.mpr ⟨mem_univ _,h,k,xy,xz,yz⟩⟩
  intro x y z xy xz yz
  have a := weight_sym w x y
  have b := weight_sym w x z
  have c := weight_sym w y z
  rcases xy.ne.lt_or_gt with h | h
  · rcases yz.ne.lt_or_gt with k | k
    · exact asc h k xy xz yz
    · rcases xz.ne.lt_or_gt with m | m
      · linarith [asc m k xz xy yz.symm]
      · linarith [asc m h xz.symm yz.symm xy]
  · rcases xz.ne.lt_or_gt with k | k
    · linarith [asc h k xy.symm yz xz]
    · rcases yz.ne.lt_or_gt with m | m
      · linarith [asc m k yz xy.symm xz.symm]
      · linarith [asc m h yz.symm xz.symm xy.symm]

theorem Core.triangle_count (core : Core G F) :
    (edgesAsc F).card ≤ (trianglesAsc F).card := by
  have inj : Function.Injective (triangleMap F) := by
    intro u v eq
    have z : triangleMap F (u-v) = 0 := by rw [map_sub,eq,sub_self]
    apply sub_eq_zero.mp
    funext t
    obtain ⟨⟨a,b⟩,mem⟩ := t
    have ab : a < b ∧ F.Adj a b := (mem_filter.mp mem).2
    have h := core.zero_weights (weight_sym (u-v)) (triangle_balanced _ z) ab.2
    simpa only [edgeWeight,min_eq_left ab.1.le,max_eq_right ab.1.le,dite_eq_left mem,Pi.zero_apply] using h
  have h := LinearMap.finrank_le_finrank_of_injective inj
  simpa only [Module.finrank_pi,Fintype.card_coe] using h

theorem edge_count_twice (F : SimpleGraph V) :
    ∑ x, (neighborsIn F univ x).card = 2 * (edgesAsc F).card := by
  let f : V → V → ℕ := fun x y => if x < y ∧ F.Adj x y then 1 else 0
  have point (x y : V) : (if F.Adj x y then 1 else 0 : ℕ) = f x y + f y x := by
    dsimp [f]
    rcases lt_trichotomy x y with h | rfl | h
    · simp [h,h.not_gt]
    · simp
    · simp [h,h.not_gt,F.adj_comm]
  have E : (edgesAsc F).card = ∑ x, ∑ y, f x y := by
    simp only [edgesAsc,card_filter,Fintype.sum_prod_type,f]
  simp only [neighborsIn,card_filter,point,sum_add_distrib,E,two_mul]
  congr 1
  exact sum_comm

omit [LinearOrder V] in
theorem sum_six (f : V → V → V → ℕ) :
    (∑ x, ∑ y, ∑ z, (f x y z + f x z y + f y x z + f y z x + f z x y + f z y x)) =
      6 * ∑ x, ∑ y, ∑ z, f x y z := by
  have outer (g : V → V → V → ℕ) :
      (∑ x, ∑ y, ∑ z, g y x z) = ∑ x, ∑ y, ∑ z, g x y z := sum_comm
  have inner (g : V → V → V → ℕ) :
      (∑ x, ∑ y, ∑ z, g x z y) = ∑ x, ∑ y, ∑ z, g x y z :=
    sum_congr rfl fun _ _ => sum_comm
  have a := outer (fun x y z => f x z y)
  have b := inner (fun x y z => f y x z)
  have c := outer (fun x y z => f z x y)
  have d := outer f
  have e := inner f
  simp only [sum_add_distrib]
  omega

theorem triangle_count_six (F : SimpleGraph V) :
    ∑ x, ∑ y ∈ neighborsIn F univ x, codegree F x y = 6 * (trianglesAsc F).card := by
  let f : V → V → V → ℕ := fun x y z =>
    if x < y ∧ y < z ∧ F.Adj x y ∧ F.Adj x z ∧ F.Adj y z then 1 else 0
  have T : (trianglesAsc F).card = ∑ x, ∑ y, ∑ z, f x y z := by
    simp only [trianglesAsc,card_filter,Fintype.sum_prod_type,f]
  rw [T,← sum_six]
  refine sum_congr rfl fun x _ => ?_
  rw [neighborsIn,sum_filter]
  refine sum_congr rfl fun y _ => ?_
  rw [codegree,card_filter,ite_sum_zero]
  refine sum_congr rfl fun z _ => ?_
  dsimp [f]
  have a := F.adj_comm (u := y) (v := x)
  have b := F.adj_comm (u := z) (v := x)
  have c := F.adj_comm (u := z) (v := y)
  by_cases u : F.Adj x y
  · by_cases v : F.Adj x z
    · by_cases w : F.Adj y z
      · simp only [a,b,c,u,v,w,ite_true,and_true]
        have e := u.ne
        have g := v.ne
        have h := w.ne
        grind
      · simp [a,b,c,w]
    · simp [a,b,c,v]
  · simp [a,b,c,u]

end Ordered

theorem Core.mean (core : Core G F) :
    0 ≤ ∑ x, ∑ y ∈ neighborsIn F univ x, ((codegree F x y : ℤ) - 3) := by
  let _ := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have counts := core.triangle_count
  have edge := edge_count_twice F
  have tri := triangle_count_six F
  have pos : 3 * (∑ x, (neighborsIn F univ x).card) ≤
      ∑ x, ∑ y ∈ neighborsIn F univ x, codegree F x y := by omega
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul]
  rw [sub_nonneg,mul_comm]
  exact_mod_cast pos

theorem Core.thick (core : Core G F) : ∃ x y, F.Adj x y ∧ 3 ≤ codegree F x y := by
  by_contra! bad
  obtain ⟨u,v,e⟩ := core.edge
  have neg (x y : V) (h : y ∈ neighborsIn F univ x) :
      (codegree F x y : ℤ) - 3 < 0 := by
    have := bad x y (mem_neighbors.mp h).2
    omega
  have nonpos (x : V) :
      (∑ y ∈ neighborsIn F univ x, ((codegree F x y : ℤ) - 3)) ≤ 0 :=
    sum_nonpos fun y h => (neg x y h).le
  have hu := (sum_eq_zero_iff_of_nonpos (fun x _ => nonpos x)).mp
    (le_antisymm (sum_nonpos (fun x _ => nonpos x)) core.mean) u (mem_univ _)
  have hv : v ∈ neighborsIn F univ u := mem_neighbors.mpr ⟨mem_univ _,e⟩
  exact (neg u v hv).ne ((sum_eq_zero_iff_of_nonpos
    (fun y h => (neg u y h).le)).mp hu v hv)

end Erdos151
