import MathProofs.ProjectiveNine.Pieces

namespace ProjectiveNine
open Finset
variable {F V : Type} [DecidableEq F] [DecidableEq V]
variable {M : Frame F V}

namespace Frame

theorem distinct_faces {x y f g h}
    (xy : M.Adj x y) (d : f ≠ g)
    (xf : x ∈ M.rim f) (xg : x ∈ M.rim g) (yf : y ∈ M.rim f) (yg : y ∈ M.rim g)
    (xh : x ∈ M.rim h) (yh : y ∈ M.rim h) : h = f ∨ h = g := by
  by_cases a : h = f
  · exact .inl a
  by_cases b : h = g
  · exact .inr b
  exact (xy.1 (M.proper d (Ne.symm a) (Ne.symm b) xf xg xh yf yg yh)).elim

theorem four {a b c d} (x : V) (ha : x ∈ M.rim a) (hb : x ∈ M.rim b)
    (hc : x ∈ M.rim c) (hd : x ∈ M.rim d)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : d = a ∨ d = b ∨ d = c := by
  have t : ({a,b,c} : Finset F) = M.star x := eq_of_subset_of_card_le
    (insert_subset (M.inc.mpr ha) (insert_subset (M.inc.mpr hb)
      (singleton_subset_iff.mpr (M.inc.mpr hc)))) (by simp [M.cubic,ab,ac,bc])
  simpa [← t] using M.inc.mpr hd

end Frame

namespace Obstruction
variable (o : Obstruction M)
include o

theorem outer {x y} {f g : M.Kept} (d : f ≠ g)
    (xf : x ∈ M.rim f) (xg : x ∈ M.rim g) (yf : y ∈ M.rim f) (yg : y ∈ M.rim g)
    (xy : x ≠ y) : M.node x ≠ M.node y := by
  intro e
  have d' := mt Subtype.ext d
  obtain ⟨a,h,t⟩ := M.internal (M.belongs x) (o.mem.mpr e.symm) xy
  have z := Frame.distinct_faces ⟨xy,_,_,d',xf,xg,yf,yg⟩ d' xf xg yf yg
    (t ▸ M.belongs x) (t ▸ (o.mem.mpr e.symm))
  rcases z with rfl|rfl
  · exact f.property h
  · exact g.property h

theorem external {x y} (e : M.Adj x y) (d : M.node x ≠ M.node y) :
    ∃ f g : M.Kept, f ≠ g ∧ x ∈ M.rim f ∧ x ∈ M.rim g ∧ y ∈ M.rim f ∧ y ∈ M.rim g := by
  have k (a : F) (l : x ∈ M.rim a) (r : y ∈ M.rim a) : (M.rim a).card ≠ 3 := by
    intro h
    let t : M.Node := ⟨M.rim a,.inr ⟨a,h,rfl⟩⟩
    exact d (((o.mem (s := t)).mp l).trans ((o.mem (s := t)).mp r).symm)
  obtain ⟨_,f,g,n,u,v,p,q⟩ := e
  exact ⟨⟨f,k f u p⟩,⟨g,k g v q⟩,fun t => n (congrArg Subtype.val t),u,v,p,q⟩

/-- A vertex of a triangular face has just one edge leading outside. -/
theorem exit {x y z : V} {f : F} (a : x ∈ M.rim f) (t : (M.rim f).card = 3)
    (e : M.Adj x y) (g : M.Adj x z) (b : M.node x ≠ M.node y) (c : M.node x ≠ M.node z) :
    y = z := by
  obtain ⟨j,k,n,xj,xk,yj,yk⟩ := o.external e b
  obtain ⟨l,m,d,xl,xm,zl,zm⟩ := o.external g c
  have ne (i : M.Kept) : (i : F) ≠ f := by rintro rfl; exact i.property t
  have nj := mt Subtype.ext n
  have found (i : M.Kept) (h : x ∈ M.rim i) : i = j ∨ i = k := by
    rcases Frame.four x xj xk a h nj (ne j) (ne k) with r|r|r
    · exact .inl (Subtype.ext r)
    · exact .inr (Subtype.ext r)
    · exact (ne i r).elim
  have r : z ∈ M.rim j ∩ M.rim k := by
    rcases found l xl with rfl|rfl <;> rcases found m xm with rfl|rfl <;>
      first | exact (d rfl).elim | exact mem_inter.mpr ⟨zl,zm⟩ | exact mem_inter.mpr ⟨zm,zl⟩
  obtain ⟨w,_,u⟩ := M.meet nj xj xk
  have v := mem_inter.mpr ⟨yj,yk⟩
  rw [u] at r v
  simp [e.1.symm,g.1.symm] at r v
  exact v.trans r.symm

/-- At most one edge can run between two distinct pieces, since two
would exhibit a square using one or two internal triangle edges. -/
theorem parallel {x y a b : V} (xy : M.Adj x y) (ab : M.Adj a b)
    (h : M.node x = M.node a) (k : M.node y = M.node b) (d : M.node x ≠ M.node y) :
    x = a ∧ y = b := by
  have xb : x ≠ b := fun e => d ((congrArg M.node e).trans k.symm)
  have ya : y ≠ a := fun e => d (h.trans (congrArg M.node e).symm)
  have one {i j : V} (h : M.node i = M.node j) (n : i ≠ j) :
      M.Adj i j ∧ ∃ w, M.node w = M.node i ∧ M.Adj i w ∧ M.Adj w j := by
    have b := o.mem.mpr h.symm
    obtain ⟨f,t,e⟩ := M.internal (M.belongs i) b n
    have i' := M.belongs i
    rw [e] at i' b
    obtain ⟨w,r,s,l,_⟩ := M.third n i' b t
    exact ⟨M.triangle t i' b n,w,o.mem.mp (e.symm ▸ l),
      M.triangle t i' l r.symm,M.triangle t l b s⟩
  by_cases u : x = a
  · subst a
    by_cases v : y = b
    · exact ⟨rfl,v⟩
    obtain ⟨_,w,m,l,r⟩ := one k v
    exact (o.no (M.square xy l r (M.symm ab) (fun z => d ((congrArg _ z).trans m)) v)).elim
  obtain ⟨xa,w,m,l,r⟩ := one h u
  by_cases v : y = b
  · subst b
    exact (o.no (M.square l r ab (M.symm xy) u (fun z => d (m.symm.trans (congrArg _ z))))).elim
  have yb := (one k v).1
  exact (o.no (M.square xy yb (M.symm ab) (M.symm xa) xb ya)).elim

end Obstruction
end ProjectiveNine
