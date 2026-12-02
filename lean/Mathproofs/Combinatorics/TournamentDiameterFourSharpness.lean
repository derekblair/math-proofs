import Mathproofs.Combinatorics.TournamentMedianOrders
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Logic.Equiv.Option

/-! The sharp lower bound for diameter at most four. -/
namespace Sumner.DiameterFour

open Sumner.MedianOrders (Tournament)

/-- The next k points in forward cyclic order on 2k+1 vertices.
    The two clauses distinguish no wrap and one wrap, without modulo. -/
def cyclicArc (k : ℕ) (x y : Fin (2*k+1)) : Prop :=
  (x.val < y.val ∧ y.val ≤ x.val+k) ∨
  (y.val < x.val ∧ y.val+(2*k+1) ≤ x.val+k)

/-- This is an actual tournament, including the degenerate k=0 host. -/
theorem cyclicTournament (k : ℕ) : Tournament (cyclicArc k) := by
  refine ⟨?_,?_,?_⟩
  · intro x h
    rcases h with h | h <;> omega
  · intro x y h h'
    rcases h with h | h <;> rcases h' with h' | h' <;> omega
  · intro x y h
    have ne : x.val ≠ y.val := fun e => h (Fin.ext e)
    simp only [cyclicArc]
    omega

private def cyclicOffset {k : ℕ} (x : Fin (2*k+1))
    (y : {y : Fin (2*k+1) // cyclicArc k x y}) : Fin k :=
  ⟨if x.val < y.val.val then y.val.val-x.val-1 else y.val.val+(2*k+1)-x.val-1, by
    have h := y.property
    change (x.val < y.val.val ∧ y.val.val ≤ x.val+k) ∨
      (y.val.val < x.val ∧ y.val.val+(2*k+1) ≤ x.val+k) at h
    split <;> omega⟩

/-- Exact out-neighbor enumeration at every vertex. -/
noncomputable def cyclicOutEquiv {k : ℕ} (x : Fin (2*k+1)) :
    {y : Fin (2*k+1) // cyclicArc k x y} ≃ Fin k := by
  apply Equiv.ofBijective (cyclicOffset x)
  constructor
  · intro y z e
    apply Subtype.ext
    apply Fin.ext
    have ey := y.val.isLt
    have ez := z.val.isLt
    have hy := y.property
    have hz := z.property
    change (x.val < y.val.val ∧ y.val.val ≤ x.val+k) ∨
      (y.val.val < x.val ∧ y.val.val+(2*k+1) ≤ x.val+k) at hy
    change (x.val < z.val.val ∧ z.val.val ≤ x.val+k) ∨
      (z.val.val < x.val ∧ z.val.val+(2*k+1) ≤ x.val+k) at hz
    have dh := congrArg Fin.val e
    change (if x.val < y.val.val then y.val.val-x.val-1 else
      y.val.val+(2*k+1)-x.val-1) =
      (if x.val < z.val.val then z.val.val-x.val-1 else
      z.val.val+(2*k+1)-x.val-1) at dh
    by_cases yl : x.val < y.val.val <;> by_cases zl : x.val < z.val.val <;>
      simp only [yl,zl,if_true,if_false] at dh <;> omega
  · intro i
    have ib := i.isLt
    have xb := x.isLt
    by_cases nowrap : x.val+i.val+1 < 2*k+1
    · let y : Fin (2*k+1) := ⟨x.val+i.val+1,nowrap⟩
      have hl : x.val < y.val := by dsimp [y]; omega
      have hu : y.val ≤ x.val+k := by dsimp [y]; omega
      refine ⟨⟨y,Or.inl ⟨hl,hu⟩⟩,?_⟩
      apply Fin.ext
      change (if x.val < y.val then y.val-x.val-1 else
        y.val+(2*k+1)-x.val-1) = i.val
      rw [if_pos hl]
      dsimp [y]
      omega
    · let y : Fin (2*k+1) := ⟨x.val+i.val+1-(2*k+1), by omega⟩
      have hl : y.val < x.val := by dsimp [y]; omega
      have hu : y.val+(2*k+1) ≤ x.val+k := by dsimp [y]; omega
      refine ⟨⟨y,Or.inr ⟨hl,hu⟩⟩,?_⟩
      apply Fin.ext
      change (if x.val < y.val then y.val-x.val-1 else
        y.val+(2*k+1)-x.val-1) = i.val
      rw [if_neg (Nat.not_lt.mpr hl.le)]
      dsimp [y]
      omega

/-- The actual directed relation of an outward star, on any labels. -/
def outwardStarArc {D : Type*} (c u v : D) : Prop :=
  u = c ∧ v ≠ c

def outwardStarGraph {D : Type*} (c : D) : SimpleGraph D :=
  SimpleGraph.fromRel (outwardStarArc c)

theorem outwardStar_asymm {D : Type*} (c : D) {u v : D} (h : outwardStarArc c u v) :
    ¬ outwardStarArc c v u := fun g => h.2 g.1

theorem outwardStar_orient {D : Type*} (c u v : D) :
    (outwardStarGraph c).Adj u v ↔ outwardStarArc c u v ∨ outwardStarArc c v u := by
  rw [outwardStarGraph,SimpleGraph.fromRel_adj]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    intro e
    rcases h with h | h
    · exact h.2 (e.symm.trans h.1)
    · exact h.2 (e.trans h.1)

private theorem outwardStar_connected {D : Type*} (c : D) :
    (outwardStarGraph c).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨c,?_⟩
  intro u
  by_cases h : u = c
  · subst u
    exact SimpleGraph.Reachable.refl c
  · exact ((outwardStar_orient c c u).mpr (Or.inl ⟨rfl,h⟩)).reachable

private theorem mandatory_star_edge {D : Type*} (c : D) {H : SimpleGraph D}
    (hC : H.Connected) (hsub : H ≤ outwardStarGraph c) (u : D) (hne : u ≠ c) :
    H.Adj c u := by
  obtain ⟨w,hw⟩ := (hC u c).nonempty_neighborSet_left hne
  have hU : H.Adj u w := hw
  rcases (outwardStar_orient c u w).mp (hsub hU) with e | e
  · exact (hne e.1).elim
  · have h : w = c := e.1
    subst w
    exact hU.symm

/-- The witness really is a tree, not just an abstract directed relation. -/
theorem outwardStar_isTree {D : Type*} (c : D) : (outwardStarGraph c).IsTree := by
  apply SimpleGraph.isTree_of_minimal_connected
  refine ⟨outwardStar_connected c,?_⟩
  intro H hC hsub u v e
  rcases (outwardStar_orient c u v).mp e with h | h
  · have hh := mandatory_star_edge c hC hsub v h.2
    exact h.1.symm ▸ hh
  · have hh := mandatory_star_edge c hC hsub u h.2
    exact h.1.symm ▸ hh.symm

theorem outwardStar_diam_le_two {D : Type*} (c : D) : (outwardStarGraph c).diam ≤ 2 := by
  letI : Nonempty D := ⟨c⟩
  have rootDist (u : D) : (outwardStarGraph c).dist c u ≤ 1 := by
    by_cases h : u = c
    · subst u
      simp
    · have e := (outwardStar_orient c c u).mpr (Or.inl ⟨rfl,h⟩)
      exact le_of_eq (SimpleGraph.dist_eq_one_iff_adj.mpr e)
  obtain ⟨u,v,eq⟩ := SimpleGraph.exists_dist_eq_diam (G := outwardStarGraph c)
  rw [← eq]
  have h := (outwardStar_connected c).dist_triangle (u := u) (v := c) (w := v)
  rw [SimpleGraph.dist_comm (G := outwardStarGraph c) (u := u) (v := c)] at h
  have hu := rootDist u
  have hv := rootDist v
  omega

/-- An outward star with more than k leaves cannot embed in the actual
    cyclic tournament. No assumption on the original labels is needed. -/
theorem outwardStar_not_in_cyclic {D : Type*} [Fintype D] (c : D) (k : ℕ)
    (large : k+2 ≤ Fintype.card D) :
    ¬ ∃ f : D ↪ Fin (2*k+1), ∀ u v, outwardStarArc c u v → cyclicArc k (f u) (f v) := by
  classical
  rintro ⟨f,hf⟩
  let mapLeaf (u : {u : D // u ≠ c}) : {v : Fin (2*k+1) // cyclicArc k (f c) v} :=
    ⟨f u.val,hf c u.val ⟨rfl,u.property⟩⟩
  have mapInj : Function.Injective mapLeaf :=
    fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h))
  have h := Fintype.card_le_of_injective mapLeaf mapInj
  rw [Fintype.card_congr (cyclicOutEquiv (f c)),Fintype.card_fin] at h
  have all := Fintype.card_congr (Equiv.optionSubtypeNe c)
  rw [Fintype.card_option] at all
  omega

/-- The matching lower bound on any original finite label set, at exactly
    2n−3 seats, including n=2. -/
theorem diameter_four_sharp_lower {D : Type*} [Fintype D] (c : D) (order : 2 ≤ Fintype.card D) :
    ∃ (G : SimpleGraph D) (A : D → D → Prop)
      (B : Fin (2*Fintype.card D-3) → Fin (2*Fintype.card D-3) → Prop),
      G.IsTree ∧ G.diam ≤ 2 ∧
      (∀ u v, G.Adj u v ↔ A u v ∨ A v u) ∧
      (∀ u v, A u v → ¬ A v u) ∧ Tournament B ∧
      ¬ ∃ f : D ↪ Fin (2*Fintype.card D-3), ∀ u v, A u v → B (f u) (f v) := by
  let n := Fintype.card D
  let k := n-2
  have hsize : 2*n-3 = 2*k+1 := by dsimp [k]; omega
  let e : Fin (2*n-3) ≃ Fin (2*k+1) := Equiv.cast (congrArg Fin hsize)
  let B x y := cyclicArc k (e x) (e y)
  have Tc := cyclicTournament k
  have TB : Tournament B := ⟨fun x => Tc.irrefl (e x),
    fun h => Tc.asymm h,fun h => Tc.complete (fun he => h (e.injective he))⟩
  refine ⟨outwardStarGraph c,outwardStarArc c,B,outwardStar_isTree c,
    outwardStar_diam_le_two c,outwardStar_orient c,fun _ _ => outwardStar_asymm c,TB,?_⟩
  rintro ⟨f,hf⟩
  have hk : k+2 ≤ Fintype.card D := by dsimp [k,n]; omega
  exact outwardStar_not_in_cyclic c k hk ⟨f.trans e.toEmbedding,hf⟩

#print axioms Sumner.DiameterFour.cyclicTournament
#print axioms Sumner.DiameterFour.cyclicOutEquiv
#print axioms Sumner.DiameterFour.outwardStar_isTree
#print axioms Sumner.DiameterFour.outwardStar_diam_le_two
#print axioms Sumner.DiameterFour.outwardStar_not_in_cyclic
#print axioms Sumner.DiameterFour.diameter_four_sharp_lower

end Sumner.DiameterFour
