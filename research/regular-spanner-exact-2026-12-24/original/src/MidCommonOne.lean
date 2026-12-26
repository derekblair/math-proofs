import MidAFull
namespace SeedTwoHub
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem twoFactor_common_one_mid_impossible (G F:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
 (hn:8≤Fintype.card V)
 (hseed:∀ v w,v≠w→¬F.Adj v w→G.Adj v w∨∃ z,G.Adj v z∧G.Adj z w)
 (hdis:∀ v w,F.Adj v w→¬G.Adj v w)
 (hf:∀ v,F.degree v=2)
 (he:G.edgeFinset.card+7≤2*Fintype.card V)
 (v a b r s w:V) (hab:a≠b) (hv:G.neighborFinset v={a,b}) (hab0:¬G.Adj a b)
 (hR:residual G a b⊆F.neighborFinset v) (hrs:residual G a b={r,s}) (hrsne:r≠s)
 (hC1:(common G a b).card=1) (hrw:G.Adj r w) (hsw:G.Adj s w) : False := by
  have hr:r∈residual G a b:=by rw [hrs]; simp
  obtain ⟨hra,hrb,hrA,hrB⟩:=residual_mem G a b r hr
  have hwa:w≠a:=fun h=>hrA (h ▸ hrw)
  have hwb:w≠b:=fun h=>hrB (h ▸ hrw)
  have hPure:∀ x∈common G a b,G.neighborFinset x={a,b}:=(twoFactor_anchor_tree_general G F hn hseed hdis hf he v a b hab hv hab0 hR).2.2.2.1
  rcases outside_partition G a b w hwa hwb with h|h|h|h
  · exact twoFactor_mid_A_impossible G F hn hseed hdis hf he v a b r s w hab hv hab0 hR hrs hrsne hC1 h hrw hsw
  · have hRswap:residual G b a=residual G a b:=by ext x; simp [residual,outside,and_comm,or_comm]
    have hCswap:common G b a=common G a b:=by simp [common,inter_comm]
    exact twoFactor_mid_A_impossible G F hn hseed hdis hf he v b a r s w hab.symm (hv.trans (pair_comm _ _)) (fun h=>hab0 h.symm) (by rw [hRswap]; exact hR) (hRswap.trans hrs) hrsne (by rw [hCswap]; exact hC1) h hrw hsw
  · have hm:r∈G.neighborFinset w:=(G.mem_neighborFinset _ _).mpr hrw.symm
    rw [hPure w h,mem_insert,mem_singleton] at hm
    exact hm.elim hra hrb
  · rw [hrs,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact hrw.ne rfl
    · exact hsw.ne rfl
#print axioms twoFactor_common_one_mid_impossible
end SeedTwoHub
