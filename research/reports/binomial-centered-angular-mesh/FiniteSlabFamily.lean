
namespace AgrawalIV1
open Real BinomialAngularKL
open scoped BigOperators

/-- Only sample-size coverage remains after the moment bound is proved
for each interval. The adjoining slab endpoints cannot omit a size. -/
def finiteSlabEndpointsCheck (l e : ℕ) : List ℕ → Bool
  | [] => decide (l=e)
  | N::Ns => decide (l≤N) && finiteSlabEndpointsCheck (N+1) e Ns

def finiteSlabPairs (l : ℕ) : List ℕ → List (ℕ×ℕ)
  | [] => []
  | N::Ns => (l,N) :: finiteSlabPairs (N+1) Ns

theorem finiteSlabPairs_covers {l e n : ℕ} {Ns : List ℕ}
    (hh : finiteSlabEndpointsCheck l e Ns=true) (hl : l≤n) (hn : n<e) :
    ∃ L N, (L,N)∈finiteSlabPairs l Ns ∧ l≤L ∧ L≤n ∧ n≤N := by
  induction Ns generalizing l with
  | nil =>
    have he : l=e := of_decide_eq_true hh
    omega
  | cons N Ns ih =>
    obtain ⟨hh0,hh1⟩ := Bool.and_eq_true_iff.1 hh
    have hlN : l≤N := of_decide_eq_true hh0
    by_cases h : n≤N
    · exact ⟨l,N,by simp [finiteSlabPairs],le_rfl,hl,h⟩
    · obtain ⟨L,R,hR,hL,hl',hr⟩ := ih hh1 (by omega)
      exact ⟨L,R,List.mem_cons_of_mem _ hR,by omega,hl',hr⟩

def finiteSlabOK (L N : ℕ) : Prop :=
  ∃ xs : List ℕ, finiteRouteCheck L N (finiteMemoMass L N) 0 (finiteIntensityCap L N) xs=true

theorem agrawal_IV1_sparse_finite_of_slabs {B : ℕ} {Ns : List ℕ}
    (hcover : finiteSlabEndpointsCheck 1 B Ns=true)
    (hslabs : ∀ L N, (L,N) ∈ finiteSlabPairs 1 Ns → finiteSlabOK L N)
    {n : ℕ} {p a : ℝ} (hn : 0<n) (hnB : n<B) (hp : 0<p) (hp₂ : p≤1/2)
    (hvar : (n:ℝ)*p*(1-p)≤400) (ha : 1/6≤a) (ha₁ : a≤7/8) :
    ∑ k ∈ Finset.range (n+1), countMass n p k *
      exp ((1-a)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)) ≤ rateBound a := by
  obtain ⟨L,N,hm,hL,hLn,hnN⟩ := finiteSlabPairs_covers hcover hn hnB
  obtain ⟨xs,hr⟩ := hslabs L N hm
  exact finiteSlab_sound hr (finiteMemoMass_sound L N) (by omega) hLn hnN hp hp₂ hvar ha ha₁

#print axioms agrawal_IV1_sparse_finite_of_slabs
end AgrawalIV1
