import WindowOddLow
open Finset Classical
namespace ShapeReduction
def shortPath {b:ℕ} (m:ℕ) (x y:Fin b):Prop:=
 (y.val=x.val+1∧y.val≤m)∨(x.val=y.val+1∧x.val≤m)
theorem shortPath_degree {b m:ℕ} (hm:m<b) (x:Fin b):
 (univ.filter (shortPath m x)).card=(if x.val<m then 1 else 0)+(if 0<x.val∧x.val≤m then 1 else 0):=by
  classical
  let L:=univ.filter (fun y:Fin b=>y.val=x.val+1∧y.val≤m)
  let R:=univ.filter (fun y:Fin b=>x.val=y.val+1∧x.val≤m)
  have he:univ.filter (shortPath m x)=L∪R:=by ext y; simp [shortPath,L,R]
  have hd:Disjoint L R:=by
    apply disjoint_left.mpr
    intro y hy hz
    have h1:=(mem_filter.mp hy).2
    have h2:=(mem_filter.mp hz).2
    omega
  have hL:L.card=if x.val<m then 1 else 0:=by
    by_cases hx:x.val<m
    · let y:Fin b:=⟨x.val+1,by omega⟩
      have hEq:L={y}:=by
        ext z
        change z∈univ.filter _↔z∈{y}
        rw [mem_filter,mem_singleton]
        simp only [mem_univ,true_and]
        exact ⟨fun h=>Fin.ext h.1,fun h=>by subst z; exact ⟨rfl,by dsimp [y]; omega⟩⟩
      rw [hEq,card_singleton,ite_eq_left hx]
    · have hEq:L=∅:=by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        have h:=(mem_filter.mp hy).2
        omega
      rw [hEq,card_empty,ite_eq_right hx]
  have hR:R.card=if 0<x.val∧x.val≤m then 1 else 0:=by
    by_cases hx:0<x.val∧x.val≤m
    · let y:Fin b:=⟨x.val-1,by have :=x.isLt; omega⟩
      have hEq:R={y}:=by
        ext z
        change z∈univ.filter _↔z∈{y}
        rw [mem_filter,mem_singleton]
        simp only [mem_univ,true_and]
        constructor
        · intro h
          apply Fin.ext
          change z.val=x.val-1
          omega
        · intro h
          subst z
          exact ⟨by dsimp [y]; omega,hx.2⟩
      rw [hEq,card_singleton,ite_eq_left hx]
    · have hEq:R=∅:=by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        have h:=(mem_filter.mp hy).2
        exact hx ⟨by omega,h.2⟩
      rw [hEq,card_empty,ite_eq_right hx]
  rw [he,card_union_of_disjoint hd,hL,hR]
theorem shortPath_degree_le {b m:ℕ} (hm:m<b) (x:Fin b):
 (univ.filter (shortPath m x)).card≤2:=by
  rw [shortPath_degree hm]
  split_ifs <;> omega
theorem shortPath_end_degree {b m:ℕ} (hm:m<b):
 (univ.filter (shortPath m (⟨m,hm⟩:Fin b))).card≤1:=by
  rw [shortPath_degree hm]
  simp
  split_ifs <;> omega
#print axioms shortPath_degree
#print axioms shortPath_end_degree
end ShapeReduction
