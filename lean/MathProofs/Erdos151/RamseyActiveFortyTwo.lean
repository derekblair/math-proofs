import MathProofs.Erdos151.RamseyActiveThirtyFive
import MathProofs.Erdos151.RamseyDualCuts

/-! At order 42 a failed transfer forces degree five and two triangles
per core edge. Count oriented edges and triangles on the surviving core. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts

variable {V : Type*} {G F : SimpleGraph V} {R : Finset V} {x y : V}

theorem neighbors_active (F : SimpleGraph V) (R : Finset V) (x : V) :
    neighborsIn F R x ⊆ active F R := by
  intro z a
  exact mem_filter.mpr ⟨(mem_neighbors.mp a).1,x,(mem_neighbors.mp a).2.symm⟩

theorem Rigid.eight_active (r : Rigid G F R 5) (sub : F ≤ G) (live : ActiveIn F R) :
    8 ≤ (active F R).card := by
  obtain ⟨v,u,w,e⟩ := live
  have deg := r.degree v (mem_filter.mpr ⟨u,w,e⟩)
  obtain ⟨z,p⟩ := card_pos.mp (show 0 < (neighborsIn F R v).card by omega)
  obtain ⟨a,f⟩ := mem_neighbors.mp p
  have deg' := r.degree z (neighbors_active F R v p)
  have cover := card_le_card (union_subset (neighbors_active F R v) (neighbors_active F R z))
  have both : neighborsIn F R v ∩ neighborsIn F R z ⊆ neighborsIn G (neighborsIn G R v) z := by
    intro b h
    obtain ⟨i,j⟩ := mem_inter.mp h
    exact mem_neighbors.mpr ⟨mem_neighbors.mpr
      ⟨(mem_neighbors.mp i).1,sub (mem_neighbors.mp i).2⟩,sub (mem_neighbors.mp j).2⟩
  have := (card_le_card both).trans (r.common u a f).le
  have := card_union_add_card_inter (neighborsIn F R v) (neighborsIn F R z)
  omega

variable [Fintype V]

theorem Rigid.internal (r : Rigid G F R 5) (sub : F ≤ G) (e : (inside F R).Adj x y) :
    codegree (inside F R) x y = 2 := by
  obtain ⟨f,u,v⟩ := e
  have eq : (univ.filter fun z => (inside F R).Adj x z ∧ (inside F R).Adj y z) =
      neighborsIn G (neighborsIn G R x) y := by
    ext z
    constructor
    · intro i
      obtain ⟨a,b⟩ := (mem_filter.mp i).2
      exact mem_neighbors.mpr ⟨mem_neighbors.mpr ⟨a.2.2,sub a.1⟩,sub b.1⟩
    intro i
    obtain ⟨j,b⟩ := mem_neighbors.mp i
    obtain ⟨h,a⟩ := mem_neighbors.mp j
    exact mem_filter.mpr ⟨mem_univ _,⟨r.closed u v h f a b,u,h⟩,
      ⟨r.closed v u h f.symm b a,v,h⟩⟩
  rw [codegree,eq]
  exact r.common u v f

theorem Rigid.twelve_active (r : Rigid G F R 5) (sub : F ≤ G) (live : ActiveIn F R) :
    12 ≤ (active F R).card := by
  let _ := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let H := inside F R
  have point (v : V) : (neighborsIn H univ v).card = if v ∈ active F R then 5 else 0 := by
    split
    next a =>
      have u := active_sub F R a
      have eq : neighborsIn H univ v = neighborsIn F R v := by
        ext z
        rw [mem_neighbors,mem_neighbors]
        exact ⟨fun h => ⟨h.2.2.2,h.2.1⟩,fun h => ⟨mem_univ _,h.2,u,h.1⟩⟩
      rw [eq,r.degree v a]
    next a =>
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro z i
      have e : (inside F R).Adj v z := (mem_neighbors.mp i).2
      exact a (mem_filter.mpr ⟨e.2.1,z,e.1⟩)
  have total : (∑ v, (neighborsIn H univ v).card) = (active F R).card * 5 := by
    simp_rw [point]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul]
  have each (v : V) :
      (∑ w ∈ neighborsIn H univ v, codegree H v w) = (neighborsIn H univ v).card * 2 := by
    have eq (w) (i : w ∈ neighborsIn H univ v) : codegree H v w = 2 :=
      r.internal sub (mem_neighbors.mp i).2
    rw [sum_congr rfl eq,sum_const,smul_eq_mul]
  have edges := edge_count_twice H
  have tri := triangle_count_six H
  simp_rw [each] at tri
  rw [← sum_mul] at tri
  have := r.eight_active sub live
  omega

/-- The only strengthening of the old cap-eight table used here is
109 edges at order 33. -/
def floor33 (n : ℕ) : ℕ := if n = 33 then 109 else edgeFloor 8 n

theorem mass42 (h : Thin G R 9) (n : R.card = 42) : 350 ≤ mass G R := by
  have low {S : Finset V} (a : Thin G S 8) : 2 * floor33 S.card ≤ mass G S := by
    unfold floor33
    split
    next eq => exact a.edges33 eq
    exact (edge_bounds 8 (by decide) a).2
  exact h.raise_floor (e := 175) n floor33 (fun _ u => low (h.away u))
    13 241 (by decide) (by decide) (by decide +kernel)

theorem free42 (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (n : R.card = 42) (live : ActiveIn F R) : FreeIn G R 10 := by
  by_cases col : ColorableOn G R
  · obtain ⟨A,B,c⟩ := col
    by_contra bad
    have low (v) (a : v ∈ active F R) : 5 ≤ (neighborsIn G R v).card := by
      obtain ⟨u,w,e⟩ := mem_filter.mp a
      have := lower_sum (k := 8) c bad ramsey_nine u
      have := lone_four core hk bd e R
      omega
    have r := rigid_of_failure (k := 8) (m := 35) (t := 29) core hk bd bad
      (by decide) (by omega) (by decide) (by decide) low
      (fun _ _ sz a => free35 core hk bd sz a) (fun _ _ sz a => free29 core hk bd sz a)
    have := r.twelve_active core.1 live
    have := mass42 (c.augmented_thin (k := 9) bad) n
    have := mass42 (c.flip.augmented_thin (k := 9) bad) n
    have := budget (k := 9) core hk bd c bad
    omega
  exact ten_of_uncolored hk (by omega) col

end Erdos151.ActiveCuts
