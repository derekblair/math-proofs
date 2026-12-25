import WindowOneBridge
open Finset Classical
namespace ShapeReduction
theorem stripE_correction (p a b m:ℕ) (hp:3≤p) (ha:a<p) (hm:m<b)
 (δ:Bool) (hpar:(p*a)%2=if δ then 1 else 0):
 ∃ Q:(Fin p⊕Fin b)→(Fin p⊕Fin b)→Prop,
 (∀ x y,Q x y↔Q y x)∧(∀ x,¬Q x x)∧
 (∀ x,(univ.filter (Q (.inl x))).card=a)∧
 (∀ x,(univ.filter (Q (.inr x))).card=(univ.filter (shortPath m x)).card+(if δ=true∧x.val=m then 1 else 0)):=by
  classical
  let u:Fin p:=⟨p-1,by omega⟩
  let v:Fin b:=⟨m,hm⟩
  have hL:∃ L:Fin p→Fin p→Prop,(∀ x y,L x y↔L y x)∧(∀ x,¬L x x)∧
      (∀ x,(univ.filter (L x)).card=a-(if δ=true∧x=u then 1 else 0)):=by
    cases δ
    · simp at hpar
      obtain ⟨L,hLs,hLl,hLd⟩:=regular_relation_exists p a ha hpar
      exact ⟨L,hLs,hLl,by simpa using hLd⟩
    · simp at hpar
      have hp1:p%2=1:=by
        by_contra h
        have hh:p%2=0:=by omega
        rw [Nat.mul_mod,hh,zero_mul] at hpar
        contradiction
      have ha1:a%2=1:=by
        rw [Nat.mul_mod,hp1,one_mul,Nat.mod_mod] at hpar
        exact hpar
      obtain ⟨L,hLs,hLl,hLd⟩:=odd_degree_one_low p a hp hp1 ha1 ha
      refine ⟨L,hLs,hLl,?_⟩
      intro x
      rw [hLd]
      have h:x=u↔x.val=p-1:=⟨fun h=>congrArg Fin.val h,fun h=>Fin.ext h⟩
      simp only [true_and,h]
      split_ifs <;> omega
  obtain ⟨L,hLs,hLl,hLd⟩:=hL
  let Q:=oneBridge L (shortPath m) δ u v
  refine ⟨Q,?_,?_,?_,?_⟩
  · rintro (x|x) (y|y) <;> simp [Q,oneBridge,hLs,shortPath,or_comm]
  · rintro (x|x)
    · exact hLl x
    · simp [Q,oneBridge,shortPath]
  · intro x
    have hh:=oneBridge_degreeL L (shortPath m) δ u x v
    rw [hLd] at hh
    have hδ:(if δ=true∧x=u then 1 else 0)≤a:=by
      split_ifs with h
      · have hpar':(p*a)%2=1:=by simpa [h.1] using hpar
        by_contra hn
        have he:a=0:=by omega
        simp [he] at hpar'
      · omega
    exact hh.trans (Nat.sub_add_cancel hδ)
  · intro x
    have hx:x=v↔x.val=m:=⟨fun h=>congrArg Fin.val h,fun h=>Fin.ext h⟩
    simpa only [hx] using oneBridge_degreeR L (shortPath m) δ u v x
#print axioms stripE_correction
end ShapeReduction
