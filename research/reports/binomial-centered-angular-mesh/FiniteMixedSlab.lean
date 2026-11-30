
namespace AgrawalIV1
open Real BinomialAngularKL
open scoped BigOperators

def finiteMixedRoute (L N : ℕ) (A : ℕ → ℕ) (l e : ℕ) : List (ℕ×Bool) → Bool
  | [] => decide (l=e)
  | (u,curve)::xs => decide (l<u ∧ u≤finiteSharpCap L N) &&
      finiteMixedCheck N l u A curve && finiteMixedRoute L N A u e xs

theorem finiteMixedRoute_append {L N : ℕ} {A : ℕ → ℕ} {l m e : ℕ} {xs ys : List (ℕ×Bool)}
    (hx : finiteMixedRoute L N A l m xs=true) (hy : finiteMixedRoute L N A m e ys=true) :
    finiteMixedRoute L N A l e (xs++ys)=true := by
  induction xs generalizing l with
  | nil =>
    have he : l=m := of_decide_eq_true hx
    subst l
    exact hy
  | cons pt xs ih =>
    obtain ⟨u,c⟩ := pt
    obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.1 hx
    change ((decide (l<u ∧ u≤finiteSharpCap L N) && finiteMixedCheck N l u A c) &&
      finiteMixedRoute L N A u e (xs++ys)) = true
    exact Bool.and_eq_true_iff.2 ⟨h₀,ih h₁⟩

theorem finiteMixedRoute_find {L N l : ℕ} {A : ℕ → ℕ} {xs : List (ℕ×Bool)} {q : ℝ}
    (h : finiteMixedRoute L N A l (finiteSharpCap L N) xs=true)
    (hl : (l:ℝ)/1024 < q) (hq : q ≤ (finiteSharpCap L N:ℝ)/1024) :
    ∃ i u c, i<u ∧ u≤finiteSharpCap L N ∧ (i:ℝ)/1024≤q ∧ q≤(u:ℝ)/1024 ∧
      finiteMixedCheck N i u A c=true := by
  induction xs generalizing l with
  | nil =>
    have he : l=finiteSharpCap L N := of_decide_eq_true h
    subst l
    linarith
  | cons pt xs ih =>
    obtain ⟨u,c⟩ := pt
    obtain ⟨h01,hr⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨hg,hc⟩ := Bool.and_eq_true_iff.1 h01
    have hv : l<u ∧ u≤finiteSharpCap L N := of_decide_eq_true hg
    by_cases hu : q≤(u:ℝ)/1024
    · exact ⟨l,u,c,hv.1,hv.2,hl.le,hu,hc⟩
    · exact ih hr (lt_of_not_ge hu)

theorem finiteMixedSlab_sound {L N n : ℕ} {A : ℕ → ℕ} {xs : List (ℕ×Bool)} {p a : ℝ}
    (hr : finiteMixedRoute L N A 0 (finiteSharpCap L N) xs=true)
    (hA : ∀ k < min N 1599+1, selfModeCap L k ≤ (A k:ℝ)/(2:ℝ)^40)
    (hLpos : 0<L) (hL : L≤n) (hN : n≤N) (hp : 0<p) (hp₂ : p≤1/2)
    (hvar : (n:ℝ)*p*(1-p)≤400) (ha : 1/6≤a) (ha₁ : a≤7/8) :
    ∑ k ∈ Finset.range (n+1), countMass n p k *
      exp ((1-a)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)) ≤ rateBound a := by
  have hn : 0<n := hLpos.trans_le hL
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hNpos : 0<N := hn.trans_le hN
  have hNR : 0<(N:ℝ) := by exact_mod_cast hNpos
  let q := (n:ℝ)*p
  have hq := finiteSharpCap_sound hLpos hL hN hp hp₂ hvar
  have hqpos : 0<q := mul_pos hnR hp
  have hcap : finiteSharpCap L N ≤ N*512 := min_le_left _ _
  have h800 : finiteSharpCap L N ≤ 800*1024 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h800R : (finiteSharpCap L N:ℝ) ≤ 800*1024 := by exact_mod_cast h800
  have hcapR : (finiteSharpCap L N:ℝ) ≤ (N:ℝ)*512 := by exact_mod_cast hcap
  have hqN : q<(N:ℝ) := by dsimp [q]; linarith
  have hq800 : q≤800 := by dsimp [q]; linarith
  obtain ⟨l,u,c,hg,huc,hl,hu,hcheck⟩ := finiteMixedRoute_find hr (by simpa using hqpos) hq
  have hU : u≤512*N := by have := huc.trans hcap; omega
  have hbase := binomial_middle_le_block hn hL hN hp (by linarith) hq800
    (l:=q) (u:=q) le_rfl le_rfl hqN (by linarith : 0≤a) le_rfl ha (by linarith)
  simp only [max_eq_left (min_le_right _ _)] at hbase
  exact hbase.trans (finiteMixedInterval_sound hcheck hg hNpos hU hA hqpos hl hu ha ha₁)

def finiteMixedSlabOK (L N : ℕ) : Prop :=
  ∃ xs : List (ℕ×Bool), finiteMixedRoute L N (finiteChoiceMass L N) 0 (finiteSharpCap L N) xs=true

theorem agrawal_IV1_sparse_finite_of_mixed_slabs {B : ℕ} {Ns : List ℕ}
    (hcover : finiteSlabEndpointsCheck 1 B Ns=true)
    (hslabs : ∀ L N, (L,N) ∈ finiteSlabPairs 1 Ns → finiteMixedSlabOK L N)
    {n : ℕ} {p a : ℝ} (hn : 0<n) (hnB : n<B) (hp : 0<p) (hp₂ : p≤1/2)
    (hvar : (n:ℝ)*p*(1-p)≤400) (ha : 1/6≤a) (ha₁ : a≤7/8) :
    ∑ k ∈ Finset.range (n+1), countMass n p k *
      exp ((1-a)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)) ≤ rateBound a := by
  obtain ⟨L,N,hm,hL,hLn,hnN⟩ := finiteSlabPairs_covers hcover hn hnB
  obtain ⟨xs,hr⟩ := hslabs L N hm
  exact finiteMixedSlab_sound hr (finiteChoiceMass_sound L N) (by omega) hLn hnN hp hp₂ hvar ha ha₁

#print axioms agrawal_IV1_sparse_finite_of_mixed_slabs
end AgrawalIV1
