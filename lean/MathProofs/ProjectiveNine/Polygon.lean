import MathProofs.ProjectiveNine.Detour
namespace ProjectiveNine
open Finset
variable {F V : Type} [DecidableEq F] [DecidableEq V]

/-- Each face's edge graph is connected. In a cubic polyhedral map the
degree condition follows from the incidence axioms. -/
def Frame.Cellular (M : Frame F V) :=
  ∀ f (B : Finset V), B ⊆ M.rim f → B.Nonempty →
    (∀ x ∈ B, ∀ y ∈ M.rim f, M.Adj x y → y ∈ B) → B = M.rim f

namespace Frame
variable (M : Frame F V)

theorem along {f x y} (_l : x ∈ M.rim f) (_r : y ∈ M.rim f) (h : M.Adj x y) :
    ∃ g, f ≠ g ∧ x ∈ M.rim g ∧ y ∈ M.rim g := by
  obtain ⟨_,a,b,d,p,q,u,v⟩ := h
  by_cases e : f = a
  · exact ⟨b,e.symm ▸ d,q,v⟩
  exact ⟨a,e,p,u⟩

theorem ends {x f} (hx : x ∈ M.rim f) :
    ∃ y z, y ≠ z ∧ y ∈ M.rim f ∧ z ∈ M.rim f ∧ M.Adj x y ∧ M.Adj x z ∧
      ∀ w ∈ M.rim f, M.Adj x w → w = y ∨ w = z := by
  have xf := M.inc.mpr hx
  obtain ⟨g,h,d,l⟩ := card_eq_two.mp (show ((M.star x).erase f).card = 2 by
    rw [card_erase_of_mem xf,M.cubic])
  have a : g ∈ (M.star x).erase f := by simp [l]
  have b : h ∈ (M.star x).erase f := by simp [l]
  have fg := (mem_erase.mp a).1.symm
  have fh := (mem_erase.mp b).1.symm
  have xg := M.inc.mp (mem_erase.mp a).2
  have xh := M.inc.mp (mem_erase.mp b).2
  obtain ⟨y,xy,ey,yf,yg⟩ := M.opposite fg hx xg
  obtain ⟨z,xz,ez,zf,zh⟩ := M.opposite fh hx xh
  have yz : y ≠ z := by rintro rfl; exact xy (M.proper fg fh d hx xg xh yf yg zh)
  refine ⟨y,z,yz,yf,zf,⟨xy,f,g,fg,hx,xg,yf,yg⟩,⟨xz,f,h,fh,hx,xh,zf,zh⟩,?_⟩
  intro w wf e
  obtain ⟨k,n,u,v⟩ := M.along hx wf e
  have kw : k ∈ (M.star x).erase f := mem_erase.mpr ⟨n.symm,M.inc.mpr u⟩
  rw [l,mem_insert,mem_singleton] at kw
  have ew : w ∈ M.rim f ∩ M.rim k := mem_inter.mpr ⟨wf,v⟩
  rcases kw with rfl|rfl
  · left; simpa [ey,e.1.symm] using ew
  · right; simpa [ez,e.1.symm] using ew

theorem ring (p : M.Cellular) (f : F) : RingOn M.Adj (M.rim f) := by
  refine ⟨fun e => M.symm e,fun e => e.1,?_,p f⟩
  intro x y a b c
  obtain ⟨z,w,n,u,v,t,j,k⟩ := M.ends a
  rcases k y b c with rfl|rfl
  · exact ⟨w,v,n.symm,j,k⟩
  · exact ⟨z,u,n,t,fun r hr er => (k r hr er).symm⟩

theorem triangle {f x y} (c : (M.rim f).card = 3)
    (l : x ∈ M.rim f) (r : y ∈ M.rim f) (d : x ≠ y) : M.Adj x y := by
  obtain ⟨a,b,n,u,v,t,j,_⟩ := M.ends l
  have e : ({x,a,b} : Finset V) = M.rim f := eq_of_subset_of_card_le
    (insert_subset l (insert_subset u (singleton_subset_iff.mpr v))) (by simp [c,n,t.1,j.1])
  rw [← e] at r
  simp [d.symm] at r
  exact r.elim (fun h => h.symm ▸ t) (fun h => h.symm ▸ j)

theorem face (p : M.Cellular) (f : F) : Cycle M.Adj (M.rim f) := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (M.rim f).card by have := M.length f; omega)
  obtain ⟨y,_,_,hy,_,e,_⟩ := M.ends hx
  obtain ⟨S,t,l,m,k⟩ := (M.ring p f).side hx hy e
  exact ⟨M.length f,x,insert y S,by simp [e.1,l],k,t.last (M.symm e) m⟩

theorem pairCycle (p : M.Cellular) {f g x} (n : f ≠ g) (xf : x ∈ M.rim f) (xg : x ∈ M.rim g) :
    Cycle M.Adj (M.rim f ∪ M.rim g) := by
  obtain ⟨y,xy,h,yf,yg⟩ := M.opposite n xf xg
  have e : M.Adj x y := ⟨xy,f,g,n,xf,xg,yf,yg⟩
  obtain ⟨S,t,l,m,k⟩ := (M.ring p f).side xf yf e
  obtain ⟨T,r,u,v,q⟩ := (M.ring p g).side xg yg e
  exact close t (r.reverse M.symm)
    (by rw [k]; exact (subset_insert _ _).trans (subset_insert _ _))
    (by rw [q]; exact (subset_insert _ _).trans (subset_insert _ _)) h l m u v xy
    ((M.length f).trans (card_le_card subset_union_left)) (by rw [k,q]; ext; simp)

end Frame
end ProjectiveNine
