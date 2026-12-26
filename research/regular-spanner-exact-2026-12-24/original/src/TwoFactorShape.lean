import AllOrderSeed
open scoped BigOperators
namespace SeedBall
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem twoFactor_below_bound_shape (G F:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hn:8≤Fintype.card V)
    (hseed:∀ v w,v≠w→¬F.Adj v w→G.Adj v w∨∃ z,G.Adj v z∧G.Adj z w)
    (hdis:∀ v w,F.Adj v w→¬G.Adj v w)
    (hf:∀ v,F.degree v=2)
    (he:G.edgeFinset.card+7≤2*Fintype.card V) :
    (∀ v,2≤G.degree v ∧ G.degree v+4≤Fintype.card V) ∧
    ∃ v a b:V,a≠b ∧ G.neighborFinset v={a,b} ∧ ¬G.Adj a b ∧
      SeedTwoHub.residual G a b⊆F.neighborFinset v := by
  classical
  have hmax:∀ v,G.degree v+4≤Fintype.card V:=by
    intro u
    by_contra! h
    have hp:0<(F.neighborFinset u).card:=by rw [F.card_neighborFinset_eq_degree,hf]; decide
    obtain ⟨x,hx⟩:=card_pos.mp hp
    have hxF:F.Adj x u:=((F.mem_neighborFinset u x).mp hx).symm
    have H:=SeedOneHub.oneHub G F 2 hseed hdis (fun v=>le_of_eq (hf v)) u x hxF (by omega)
    omega
  have hmin:∀ v,2≤G.degree v:=by
    intro v
    have hc:=seed_reach_count G F hseed v
    have hf' := hf v
    by_contra! h
    have hcase:G.degree v=0∨G.degree v=1:=by omega
    rcases hcase with h0|h1
    · have hcard:(G.neighborFinset v).card=0:=by rw [G.card_neighborFinset_eq_degree,h0]
      rw [card_eq_zero.mp hcard,sum_empty] at hc
      omega
    · have hcard:(G.neighborFinset v).card=1:=by rw [G.card_neighborFinset_eq_degree,h1]
      obtain ⟨u,hu⟩:=card_eq_one.mp hcard
      rw [hu,sum_singleton] at hc
      have hh:=hmax u
      omega
  refine ⟨fun v=>⟨hmin v,hmax v⟩,?_⟩
  have htwo:∃ v,G.degree v=2:=by
    by_contra! hno
    have hthree:∀ v,3≤G.degree v:=fun v=>by have h1:=hmin v; have h2:=hno v; omega
    let n:ℝ:=Fintype.card V
    let e:ℝ:=G.edgeFinset.card
    have hnR:8≤n:=by dsimp [n]; exact_mod_cast hn
    have hR:e+7≤2*n:=by dsimp [e,n]; exact_mod_cast he
    have hsum:(∑ v:V,(G.degree v:ℝ))=2*e:=by dsimp [e]; exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hglobal:n^2≤n*3+∑ v:V,(G.degree v:ℝ)^2:=by
      dsimp [n]
      exact_mod_cast seed_global_count G F hseed 2 (fun v=>le_of_eq (hf v))
    have hex:(∑ v:V,((G.degree v:ℝ)-3))=2*e-3*n:=by
      rw [sum_sub_distrib,hsum,sum_const,card_univ,nsmul_eq_mul]
      dsimp [n]; ring
    have hnon:0≤2*e-3*n:=by rw [←hex]; exact sum_nonneg (fun v _=>sub_nonneg.mpr (by exact_mod_cast hthree v))
    have hN:14≤n:=by linarith
    have hp:∀ v,(G.degree v:ℝ)^2≤(n-1)*((G.degree v:ℝ)-3)+9:=by
      intro v
      have hl:(3:ℝ)≤G.degree v:=by exact_mod_cast hthree v
      have hu:(G.degree v:ℝ)+4≤n:=by dsimp [n]; exact_mod_cast hmax v
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0≤n-4-(G.degree v:ℝ) by linarith)]
    have hq:=sum_le_sum (s:=(univ:Finset V)) (fun v _=>hp v)
    rw [sum_add_distrib,←mul_sum,hex,sum_const,card_univ,nsmul_eq_mul] at hq
    change (∑ v:V,(G.degree v:ℝ)^2)≤(n-1)*(2*e-3*n)+n*9 at hq
    have hb:2*e-3*n≤n-14:=by linarith
    have hh:=mul_le_mul_of_nonneg_left hb (show 0≤n-1 by linarith)
    nlinarith
  obtain ⟨v,hv⟩:=htwo
  have hN:(G.neighborFinset v).card=2:=by rw [G.card_neighborFinset_eq_degree,hv]
  obtain ⟨a,b,hab,hN⟩:=card_eq_two.mp hN
  have hva:G.Adj v a:=(G.mem_neighborFinset v a).mp (by rw [hN]; simp)
  have hvb:G.Adj v b:=(G.mem_neighborFinset v b).mp (by rw [hN]; simp)
  have hR:SeedTwoHub.residual G a b⊆F.neighborFinset v:=by
    intro r hr
    obtain ⟨hra,hrb,hrA,hrB⟩:=SeedTwoHub.residual_mem G a b r hr
    have hvr:v≠r:=fun h=>hrA (h ▸ hva)
    have hfvr:F.Adj v r:=by
      by_contra hno
      rcases hseed v r hvr hno with he|⟨z,h1,h2⟩
      · have hm:=(G.mem_neighborFinset v r).mpr he
        rw [hN] at hm
        simp only [mem_insert,mem_singleton] at hm
        exact hm.elim hra hrb
      · have hm:=(G.mem_neighborFinset v z).mpr h1
        rw [hN] at hm
        simp only [mem_insert,mem_singleton] at hm
        rcases hm with ha|hb
        · exact hrA (ha ▸ h2.symm)
        · exact hrB (hb ▸ h2.symm)
    exact (F.mem_neighborFinset v r).mpr hfvr
  have hRC:=card_le_card hR
  rw [F.card_neighborFinset_eq_degree,hf] at hRC
  have hpair:=SeedTwoHub.pairBound G F 2 (by decide) hseed (fun v=>le_of_eq (hf v)) (by omega) a b hab hRC hmax
  have hab':¬G.Adj a b:=by
    intro h
    rw [SeedTwoHub.hubEdge,ite_eq_left h] at hpair
    omega
  exact ⟨v,a,b,hab,hN,hab',hR⟩
#print axioms twoFactor_below_bound_shape
end SeedBall
