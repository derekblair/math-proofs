import WindowFUnion
open Finset Classical
namespace ShapeReduction
def betaR {d β s:ℕ} (L:(Option (Fin β)⊕Fin s)↪Fin d):Option (Fin β)→Finset (Fin d)
 | none=>insert (L (.inl none)) (univ.map ((⟨Sum.inr,Sum.inr_injective⟩ : Fin s↪Option (Fin β)⊕Fin s).trans L))
 | some i=>{L (.inl (some i))}
def betaX {d β a:ℕ} (N:(Fin a⊕Fin β)↪Fin d):Option (Fin β)→Finset (Fin d)
 | none=>univ.map ((⟨Sum.inl,Sum.inl_injective⟩ : Fin a↪Fin a⊕Fin β).trans N)
 | some i=>{N (.inr i)}
theorem betaR_mem {d β s:ℕ} (L:(Option (Fin β)⊕Fin s)↪Fin d) (x:Option (Fin β)⊕Fin s) (i:Option (Fin β)):
 L x∈betaR L i↔(match x,i with
 | .inl k,j=>k=j
 | .inr _,none=>True
 | .inr _,some _=>False):=by
  classical
  rcases x with (k|k)|x <;> rcases i with _|i <;> simp [betaR,mem_map,Function.Embedding.trans_apply,L.injective.eq_iff]
theorem betaX_mem {d β a:ℕ} (N:(Fin a⊕Fin β)↪Fin d) (x:Fin a⊕Fin β) (i:Option (Fin β)):
 N x∈betaX N i↔(match x,i with
 | .inl _,none=>True
 | .inl _,some _=>False
 | .inr _,none=>False
 | .inr k,some j=>k=j):=by
  classical
  rcases x with x|x <;> rcases i with _|i <;> simp [betaX,mem_map,Function.Embedding.trans_apply,N.injective.eq_iff]
theorem betaR_support {d β s:ℕ} (L:(Option (Fin β)⊕Fin s)↪Fin d) (i:Option (Fin β)) (x:Fin d)
 (h:x∈betaR L i):∃ y,L y=x:=by
  cases i with
  | none =>
    rcases mem_insert.mp h with he|hm
    · exact ⟨.inl none,he.symm⟩
    · obtain ⟨y,hy,he⟩:=mem_map.mp hm
      exact ⟨.inr y,he⟩
  | some i => exact ⟨.inl (some i),(mem_singleton.mp h).symm⟩
theorem betaX_support {d β a:ℕ} (N:(Fin a⊕Fin β)↪Fin d) (i:Option (Fin β)) (x:Fin d)
 (h:x∈betaX N i):∃ y,N y=x:=by
  cases i with
  | none =>
    obtain ⟨y,hy,he⟩:=mem_map.mp h
    exact ⟨.inl y,he⟩
  | some i=>exact ⟨.inr i,(mem_singleton.mp h).symm⟩
theorem betaR_card {d β s:ℕ} (L:(Option (Fin β)⊕Fin s)↪Fin d) (i:Option (Fin β)):
 (betaR L i).card=if i=none then s+1 else 1:=by
  classical
  cases i with
  | none =>
    have h:L (.inl none)∉univ.map ((⟨Sum.inr,Sum.inr_injective⟩ : Fin s↪Option (Fin β)⊕Fin s).trans L):=by simp [mem_map,Function.Embedding.trans_apply,L.injective.eq_iff]
    simp [betaR,card_insert_of_notMem h,card_map,Fintype.card_fin]
  | some i=>simp [betaR]
theorem betaX_card {d β a:ℕ} (N:(Fin a⊕Fin β)↪Fin d) (i:Option (Fin β)):
 (betaX N i).card=if i=none then a else 1:=by
  cases i <;> simp [betaX,card_map,Fintype.card_fin]
theorem betaR_disjoint {d β s:ℕ} (L:(Option (Fin β)⊕Fin s)↪Fin d) (i j:Option (Fin β)) (h:i≠j):
 Disjoint (betaR L i) (betaR L j):=by
  apply disjoint_left.mpr
  intro x hi hj
  obtain ⟨y,rfl⟩:=betaR_support L i x hi
  rw [betaR_mem] at hi hj
  rcases y with y|y <;> cases i <;> cases j <;> simp_all
theorem betaX_disjoint {d β a:ℕ} (N:(Fin a⊕Fin β)↪Fin d) (i j:Option (Fin β)) (h:i≠j):
 Disjoint (betaX N i) (betaX N j):=by
  apply disjoint_left.mpr
  intro x hi hj
  obtain ⟨y,rfl⟩:=betaX_support N i x hi
  rw [betaX_mem] at hi hj
  rcases y with y|y <;> cases i <;> cases j <;> simp_all
#print axioms betaR_mem
#print axioms betaR_disjoint
#print axioms betaX_disjoint
end ShapeReduction
