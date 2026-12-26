import MathProofs.Erdos151.Later

/-! What remains in orders 63 and 64 if neither anchor construction succeeds. -/

noncomputable section
open Finset
open scoped Classical

namespace Erdos151

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {x y : V}

theorem no_cheap_pair (core : Core G F) (hk : G.CliqueFree 4)
    (bounded : Bounded G) (no : ¬ ShortPlan G F) (e : F.Adj x y) :
    ¬ Affordable G x y := by
  intro b
  obtain ⟨A,R,l,n,r,s⟩ := plan_of_pair core hk bounded e b
  exact no ⟨A,R,11,l,n,r,by omega⟩

theorem remaining_codegrees (core : Core G F) (hk : G.CliqueFree 4)
    (bounded : Bounded G) (lo : 63 ≤ Fintype.card V)
    (no : ¬ ShortPlan G F) (e : F.Adj x y) :
    2 ≤ codegree F x y ∧ codegree F x y ≤ codegree G x y ∧
      codegree G x y ≤ 4 ∧ (Fintype.card V = 64 → codegree G x y ≤ 3) ∧
      (4 ≤ codegree G x y → (neighborsIn G univ x).card = 12) := by
  have pair := no_cheap_pair core hk bounded no e
  have a := bounded x
  have b := bounded y
  unfold Affordable at pair
  refine ⟨core.codegree_two e,core.host_codegree x y,by omega,by omega,by omega⟩

/-- When all core edges have core codegree at most three, equality holds throughout. -/
theorem cubic_of_cap (core : Core G F)
    (cap : ∀ ⦃x y⦄, F.Adj x y → codegree F x y ≤ 3) (e : F.Adj x y) :
    codegree F x y = 3 := by
  have term (u v : V) (h : v ∈ neighborsIn F univ u) :
      (codegree F u v : ℤ) - 3 ≤ 0 := by
    have := cap (mem_neighbors.mp h).2
    omega
  have row (u : V) :
      (∑ v ∈ neighborsIn F univ u, ((codegree F u v : ℤ) - 3)) ≤ 0 :=
    sum_nonpos (term u)
  have all := le_antisymm (sum_nonpos (fun u (_ : u ∈ univ) => row u)) core.mean
  have xrow := (sum_eq_zero_iff_of_nonpos (fun u _ => row u)).mp all x (mem_univ _)
  have p := (sum_eq_zero_iff_of_nonpos (term x)).mp xrow y
    (mem_neighbors.mpr ⟨mem_univ _,e⟩)
  omega

/-- An extra retained vertex saves one deletion. In particular, the links
at endpoints of a high edge have at most ten vertices. -/
theorem small_pool (core : Core G F) (hk : G.CliqueFree 4)
    (bounded : Bounded G) (no : ¬ ShortPlan G F) (e : F.Adj x y)
    (near : 67 ≤ Fintype.card V + codegree G x y) :
    (pool G F univ x y).card ≤ 5 := by
  by_contra! many
  have supp : ∀ ⦃u v⦄, F.Adj u v → u ∈ (univ : Finset V) := fun _ _ _ => mem_univ _
  have sub : pool G F univ x y ⊆ neighborsIn G univ x := pool_sub core (Subset.refl _)
  have tf : TriangleFreeOn G (pool G F univ x y) := fun _ _ _ a b c =>
    (neighborhood_free G hk univ x).1 (sub a) (sub b) (sub c)
  obtain ⟨J,j,jn,ij⟩ := triple_of_six tf many
  obtain ⟨K,k,kn,ik⟩ := pool_pair core hk supp e.symm
  obtain ⟨S,_,l,n,z,hz,f⟩ := retain_pairs core supp e j k ij ik (by omega)
  rw [card_univ] at n
  rw [common_count] at near
  have a := bounded x
  have b := bounded y
  obtain ⟨A,R,L,N,r,h⟩ := trim_pair core hk bounded e l (by omega) hz f
  exact no ⟨A,R,11,L,N,r,by omega⟩

theorem small_degree (core : Core G F) (hk : G.CliqueFree 4)
    (bounded : Bounded G) (no : ¬ ShortPlan G F) (e : F.Adj x y)
    (near : 67 ≤ Fintype.card V + codegree G x y) :
    (neighborsIn F univ x).card ≤ 6 + codegree G x y := by
  have sz := small_pool core hk bounded no e near
  let N := neighborsIn F univ x
  let Y := neighborsIn G univ y
  have sub : N ⊆ neighborsIn G univ x := fun _ h =>
    mem_neighbors.mpr ⟨mem_univ _,core.1 (mem_neighbors.mp h).2⟩
  have upper : (N ∩ Y).card ≤ codegree G x y := by
    rw [common_count]
    exact card_le_card (inter_subset_inter_right sub)
  have drop : N \ Y ⊆ insert y (pool G F univ x y) := by
    intro z hz
    by_cases eq : z = y
    · exact mem_insert.mpr (Or.inl eq)
    · exact mem_insert_of_mem (mem_erase.mpr ⟨eq,hz⟩)
  have lose := (card_le_card drop).trans (card_insert_le _ _)
  have sum := card_sdiff_add_card_inter N Y
  change N.card ≤ _
  omega

end Erdos151
