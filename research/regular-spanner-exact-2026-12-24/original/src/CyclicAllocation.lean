import WindowSeedExtend
import Mathlib.Algebra.BigOperators.Fin
open Finset Classical
namespace ShapeReduction
theorem cyclic_bipartite_allocation {m p j:ℕ} (a:Fin m→ℕ)
 (ha:∀ x,a x≤p) (hs:∑ x,a x=j*p) :
 ∃ B:Fin m→Fin p→Prop,
 (∀ x,(univ.filter (B x)).card=a x) ∧
 (∀ y,(univ.filter (fun x=>B x y)).card=j) := by
  classical
  let E:(Σ x:Fin m,Fin (a x))≃Fin j×Fin p:=
    finSigmaFinEquiv.trans ((finCongr hs).trans finProdFinEquiv.symm)
  have hval (x:Fin m) (i:Fin (a x)):
    (E ⟨x,i⟩).2.val=(∑ z:Fin x.val,a (Fin.castLE x.isLt.le z)+i.val)%p:=by
    change (finProdFinEquiv.symm (finCongr hs (finSigmaFinEquiv ⟨x,i⟩))).2.val=_
    change (finSigmaFinEquiv ⟨x,i⟩).val%p=_
    rw [finSigmaFinEquiv_apply]
  have hinj (x:Fin m) (i l:Fin (a x)) (h:(E ⟨x,i⟩).2=(E ⟨x,l⟩).2):i=l:=by
    have hv:=congrArg Fin.val h
    rw [hval,hval] at hv
    have hMod:(i.val)≡l.val [MOD p]:=Nat.ModEq.add_left_cancel' _ hv
    apply Fin.ext
    change i.val%p=l.val%p at hMod
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt (ha x)),Nat.mod_eq_of_lt (lt_of_lt_of_le l.isLt (ha x))] at hMod
    exact hMod
  let B:Fin m→Fin p→Prop:=fun x y=>∃ i:Fin (a x),(E ⟨x,i⟩).2=y
  refine ⟨B,?_,?_⟩
  · intro x
    have h:(univ:Finset (Fin (a x))).card=(univ.filter (B x)).card:=by
      apply card_bij (fun i _=>(E ⟨x,i⟩).2)
      · intro i hi
        exact mem_filter.mpr ⟨mem_univ _,i,rfl⟩
      · intro i _ l _ h
        exact hinj x i l h
      · intro y hy
        obtain ⟨i,hi⟩:=(mem_filter.mp hy).2
        exact ⟨i,mem_univ _,hi⟩
    rw [card_univ,Fintype.card_fin] at h
    convert h.symm using 1
    congr 1
    ext z
    simp
  · intro y
    have h:(univ:Finset (Fin j)).card=(univ.filter (fun x=>B x y)).card:=by
      apply card_bij (fun i _=>(E.symm (i,y)).1)
      · intro i hi
        refine mem_filter.mpr ⟨mem_univ _,(E.symm (i,y)).2,?_⟩
        have hh:=congrArg Prod.snd (E.apply_symm_apply (i,y))
        exact hh
      · intro i _ l _ h
        let s:=E.symm (i,y)
        let t:=E.symm (l,y)
        have hst:s.1=t.1:=h
        have he:(E s).2=(E t).2:=by simp [s,t]
        have hj:s=t:=by
          rcases s with ⟨sx,si⟩
          rcases t with ⟨tx,ti⟩
          dsimp only at hst
          subst tx
          have hji:si=ti:=hinj sx si ti he
          subst ti
          rfl
        have hf:=congrArg (fun z=> (E z).1) hj
        simpa [s,t] using hf
      · intro x hx
        obtain ⟨i,hi⟩:=(mem_filter.mp hx).2
        let z:Fin j:=(E ⟨x,i⟩).1
        have he:(z,y)=E ⟨x,i⟩:=Prod.ext rfl hi.symm
        exact ⟨z,mem_univ _,by rw [he,E.symm_apply_apply]⟩
    rw [card_univ,Fintype.card_fin] at h
    convert h.symm using 1
    congr 1
    ext z
    simp
#print axioms cyclic_bipartite_allocation
end ShapeReduction
