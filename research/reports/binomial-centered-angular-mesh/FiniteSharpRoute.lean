namespace AgrawalIV1
open Real BinomialAngularKL
open scoped BigOperators

def finiteSharpRouteCheck (L N : ℕ) (A : ℕ → ℕ) (l e : ℕ) : List ℕ → Bool
  | [] => decide (l=e)
  | u::xs => decide (l<u ∧ u≤finiteSharpCap L N) &&
      finiteIntervalCheckFn L N l u A && finiteSharpRouteCheck L N A u e xs

theorem finiteSharpRoute_append {L N : ℕ} {A : ℕ → ℕ} {l m e : ℕ} {xs ys : List ℕ}
    (hx : finiteSharpRouteCheck L N A l m xs=true) (hy : finiteSharpRouteCheck L N A m e ys=true) :
    finiteSharpRouteCheck L N A l e (xs++ys)=true := by
  induction xs generalizing l with
  | nil =>
    have he : l=m := of_decide_eq_true hx
    subst l
    exact hy
  | cons u xs ih =>
    obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.1 hx
    change ((decide (l<u ∧ u≤finiteSharpCap L N) && finiteIntervalCheckFn L N l u A) &&
      finiteSharpRouteCheck L N A u e (xs++ys)) = true
    exact Bool.and_eq_true_iff.2 ⟨h₀,ih h₁⟩

theorem finiteSharpRoute_find {L N l : ℕ} {A : ℕ → ℕ} {xs : List ℕ} {q : ℝ}
    (h : finiteSharpRouteCheck L N A l (finiteSharpCap L N) xs=true)
    (hl : (l:ℝ)/1024 < q) (hq : q ≤ (finiteSharpCap L N:ℝ)/1024) :
    ∃ i u, i<u ∧ u≤finiteSharpCap L N ∧ (i:ℝ)/1024≤q ∧ q≤(u:ℝ)/1024 ∧
      finiteIntervalCheckFn L N i u A=true := by
  induction xs generalizing l with
  | nil =>
    have he : l=finiteSharpCap L N := of_decide_eq_true h
    subst l
    linarith
  | cons u xs ih =>
    obtain ⟨h01,hr⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨hg,hc⟩ := Bool.and_eq_true_iff.1 h01
    have hv : l<u ∧ u≤finiteSharpCap L N := of_decide_eq_true hg
    by_cases hu : q≤(u:ℝ)/1024
    · exact ⟨l,u,hv.1,hv.2,hl.le,hu,hc⟩
    · exact ih hr (lt_of_not_ge hu)

theorem finiteSharpSlab_sound {L N n : ℕ} {A : ℕ → ℕ} {xs : List ℕ} {p a : ℝ}
    (hr : finiteSharpRouteCheck L N A 0 (finiteSharpCap L N) xs=true)
    (hA : ∀ k < min N 1599+1, selfModeCap L k ≤ (A k:ℝ)/(2:ℝ)^40)
    (hLpos : 0<L) (hL : L≤n) (hN : n≤N) (hp : 0<p) (hp₂ : p≤1/2)
    (hvar : (n:ℝ)*p*(1-p)≤400) (ha : 1/6≤a) (ha₁ : a≤7/8) :
    ∑ k ∈ Finset.range (n+1), countMass n p k *
      exp ((1-a)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)) ≤ rateBound a := by
  have hn : 0<n := hLpos.trans_le hL
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hq := finiteSharpCap_sound hLpos hL hN hp hp₂ hvar
  have hcap : finiteSharpCap L N ≤ N*512 := min_le_left _ _
  have h800 : finiteSharpCap L N ≤ 800*1024 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h800R : (finiteSharpCap L N:ℝ) ≤ 800*1024 := by exact_mod_cast h800
  obtain ⟨l,u,hg,huc,hl,hu,hcheck⟩ := finiteSharpRoute_find hr (by simpa using mul_pos hnR hp) hq
  have hNpos : 0<N := hn.trans_le hN
  have hNl : u<1024*N := by omega
  have hNu : (u:ℝ)/1024<(N:ℝ) := (div_lt_iff₀ (by norm_num)).2
    (by exact_mod_cast (show u<N*1024 by omega))
  have hbase := binomial_middle_le_block hn hL hN hp (by linarith)
    (by linarith) hl hu hNu (by linarith : 0≤a) le_rfl ha (by linarith)
  exact hbase.trans (finiteIntervalCheck_soundFn hcheck hg.le (by omega) hNl hA ha ha₁)


def finiteSharpSlabOK (L N : ℕ) : Prop :=
  ∃ xs : List ℕ, finiteSharpRouteCheck L N (finiteChoiceMass L N) 0 (finiteSharpCap L N) xs=true

theorem agrawal_IV1_sparse_finite_of_sharp_slabs {B : ℕ} {Ns : List ℕ}
    (hcover : finiteSlabEndpointsCheck 1 B Ns=true)
    (hslabs : ∀ L N, (L,N) ∈ finiteSlabPairs 1 Ns → finiteSharpSlabOK L N)
    {n : ℕ} {p a : ℝ} (hn : 0<n) (hnB : n<B) (hp : 0<p) (hp₂ : p≤1/2)
    (hvar : (n:ℝ)*p*(1-p)≤400) (ha : 1/6≤a) (ha₁ : a≤7/8) :
    ∑ k ∈ Finset.range (n+1), countMass n p k *
      exp ((1-a)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)) ≤ rateBound a := by
  obtain ⟨L,N,hm,hL,hLn,hnN⟩ := finiteSlabPairs_covers hcover hn hnB
  obtain ⟨xs,hr⟩ := hslabs L N hm
  exact finiteSharpSlab_sound hr (finiteChoiceMass_sound L N) (by omega) hLn hnN hp hp₂ hvar ha ha₁

#print axioms agrawal_IV1_sparse_finite_of_sharp_slabs
end AgrawalIV1
