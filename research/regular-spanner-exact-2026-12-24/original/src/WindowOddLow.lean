import WindowRegAvoid
open Finset Classical
namespace ShapeReduction
def middleMatch {p:ℕ} (x y:Fin p):Prop:=
 (x.val<p/2∧y.val=x.val+p/2)∨(y.val<p/2∧x.val=y.val+p/2)
theorem middleMatch_degree {p:ℕ} (hp:3≤p) (hodd:p%2=1) (x:Fin p):
 (univ.filter (middleMatch x)).card=if x.val=p-1 then 0 else 1:=by
  classical
  by_cases hlow:x.val<p/2
  · let y:Fin p:=⟨x.val+p/2,by omega⟩
    have he:univ.filter (middleMatch x)={y}:=by
      ext w
      rw [mem_filter,mem_singleton]
      simp only [mem_univ,true_and]
      constructor
      · intro h
        rcases h with h|h
        · exact Fin.ext h.2
        · have hh:=h.2
          omega
      · intro h
        subst w
        exact Or.inl ⟨hlow,rfl⟩
    rw [he,card_singleton,ite_eq_right (by omega)]
  · by_cases hend:x.val=p-1
    · have he:univ.filter (middleMatch x)=∅:=by
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw
        rcases (mem_filter.mp hw).2 with h|h <;> omega
      rw [he,card_empty,ite_eq_left hend]
    · let y:Fin p:=⟨x.val-p/2,by omega⟩
      have he:univ.filter (middleMatch x)={y}:=by
        ext w
        rw [mem_filter,mem_singleton]
        simp only [mem_univ,true_and]
        constructor
        · intro h
          rcases h with h|h
          · exact False.elim (hlow h.1)
          · apply Fin.ext
            change w.val=x.val-p/2
            omega
        · intro h
          subst w
          exact Or.inr ⟨by dsimp [y]; omega,by dsimp [y]; omega⟩
      rw [he,card_singleton,ite_eq_right hend]
theorem odd_degree_one_low (p a:ℕ) (hp:3≤p) (hpo:p%2=1) (hao:a%2=1) (ha:a<p):
 ∃ Q:Fin p→Fin p→Prop,(∀ x y,Q x y↔Q y x)∧(∀ x,¬Q x x)∧
 (∀ x,(univ.filter (Q x)).card=if x.val=p-1 then a-1 else a):=by
  classical
  obtain ⟨P,hPs,hPl,hPd,hAvoid⟩:=regular_relation_avoid_mid p (a-1) (by omega) hpo (by omega)
  let Q:=fun x y=>P x y∨middleMatch x y
  have hDis (x y:Fin p):middleMatch x y→¬P x y:=by
    intro hm hP
    obtain ⟨h1,h2⟩:=hAvoid _ _ hP
    rw [Fin.val_sub] at h1 h2
    rcases hm with ⟨hx,hy⟩|⟨hy,hx⟩
    · have hh:(p-x.val)+y.val=p+p/2:=by omega
      rw [hh,Nat.add_mod_left,Nat.mod_eq_of_lt (show p/2<p by omega)] at h1
      contradiction
    · have hh:(p-x.val)+y.val=p/2+1:=by omega
      rw [hh,Nat.mod_eq_of_lt (show p/2+1<p by omega)] at h2
      contradiction
  refine ⟨Q,?_,?_,?_⟩
  · intro x y
    simp [Q,middleMatch,hPs,or_comm]
  · intro x h
    rcases h with h|h
    · exact hPl _ h
    · rcases h with h|h <;> omega
  · intro x
    have he:univ.filter (Q x)=(univ.filter (P x))∪(univ.filter (middleMatch x)):=by
      ext y
      simp [Q]
    have hd:Disjoint (univ.filter (P x)) (univ.filter (middleMatch x)):=by
      apply disjoint_left.mpr
      intro y hy hm
      exact hDis x y (mem_filter.mp hm).2 (mem_filter.mp hy).2
    have hh:(univ.filter (Q x)).card=(univ.filter (P x)).card+(univ.filter (middleMatch x)).card:=by rw [he,card_union_of_disjoint hd]
    have hres:(univ.filter (Q x)).card=if x.val=p-1 then a-1 else a:=by
      rw [hh,hPd,middleMatch_degree hp hpo]
      split_ifs <;> omega
    convert hres using 1
    congr 2
#print axioms odd_degree_one_low
end ShapeReduction
