import WindowDPacking
open Finset Classical
namespace ShapeReduction
theorem window_caseD_seed (d p c r:ℕ) (hp:2≤p) (hc:1≤c) (hr:r<2*p)
 (hj:d+1-p=2*p*c+r) (hpd:p≤d+1)
 (hpar:(p*r)%2=0) (hcase:2≤c∨r<p):
 GoodSeed (d+p-1) (2*d+p) (2*p+2*d-2+(d+1-p-c)):=by
  classical
  have hd:1≤d:=by omega
  by_cases he:c=1
  · subst c
    have hrp:r<p:=hcase.resolve_left (by omega)
    let α:Fin 1→ℕ:=fun _=>r
    have hsum:∑ i,α i=r:=by simp [α]
    refine window_caseD_packing hd (by omega) hpd (by decide) α (by rw [hsum]; omega) (by rw [hsum]; omega) ?_
    intro X hX hXd
    let i:Fin 1:=0
    obtain ⟨Q,hQs,hQl,hQsupp,hQdeg⟩:=degree_regular_on_block (X i) p r (hX i) hrp hpar
    refine ⟨Q,hQs,hQl,?_,?_⟩
    · intro x y h
      obtain ⟨hx,hy⟩:=hQsupp _ _ h
      exact ⟨⟨i,hx⟩,⟨i,hy⟩⟩
    · intro j x hx
      have hj:j=i:=Subsingleton.elim _ _
      rw [hj] at hx
      rw [hQdeg,ite_eq_left hx]
  · have hc2:2≤c:=by omega
    let i0:Fin c:=⟨0,by omega⟩
    let i1:Fin c:=⟨1,by omega⟩
    have h01:i0≠i1:=by intro h; have hh:=congrArg Fin.val h; change 0=1 at hh; omega
    let a:=r/2
    let b:=(r+1)/2
    let α:Fin c→ℕ:=fun i=>(if i=i0 then a else 0)+(if i=i1 then b else 0)
    have ha:a<p:=by dsimp [a]; omega
    have hb:b=a∨b=a+1:=by dsimp [a,b]; omega
    have hab:a+b=r:=by dsimp [a,b]; omega
    have hsum:∑ i,α i=r:=by
      dsimp [α]
      rw [sum_add_distrib]
      simp [hab]
    refine window_caseD_packing hd (by omega) hpd hc α (by rw [hsum]; omega) ?_ ?_
    · rw [hsum]
      have hh:d+1=p+(2*p*c+r):=by omega
      rw [show 2*p*c=2*(c*p) from by ring] at hh
      omega
    · intro X hX hXd
      obtain ⟨Q,hQs,hQl,hQsupp,hQdeg⟩:=degree_two_blocks (X i0) (X i1) p a b hp (hX i0) (hX i1) (hXd i0 i1 h01) ha hb (by rw [hab]; exact hpar)
      refine ⟨Q,hQs,hQl,?_,?_⟩
      · intro x y h
        obtain ⟨hx,hy⟩:=hQsupp _ _ h
        exact ⟨(mem_union.mp hx).elim (fun h=>⟨i0,h⟩) (fun h=>⟨i1,h⟩),(mem_union.mp hy).elim (fun h=>⟨i0,h⟩) (fun h=>⟨i1,h⟩)⟩
      · intro i x hx
        by_cases hi0:i=i0
        · subst i
          rw [hQdeg,ite_eq_left hx]
          simp [α,h01]
        · by_cases hi1:i=i1
          · subst i
            have hn:x∉X i0:=fun h=>disjoint_left.mp (hXd i1 i0 hi0) hx h
            rw [hQdeg,ite_eq_right hn,ite_eq_left hx]
            simp [α,hi0]
          · have hn0:x∉X i0:=fun h=>disjoint_left.mp (hXd i i0 hi0) hx h
            have hn1:x∉X i1:=fun h=>disjoint_left.mp (hXd i i1 hi1) hx h
            rw [hQdeg,ite_eq_right hn0,ite_eq_right hn1]
            simp [α,hi0,hi1]
#print axioms window_caseD_seed
end ShapeReduction
