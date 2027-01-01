import MathProofs.HasseJump.ExpressionExteriorMatching

/-! # The interval lower bound is unbounded at palette two -/

namespace HasseJump.Clique.Search.Exterior.Matching
open HasseTreedepth Param Term Finset
open Profiles (width target)

private theorem pairs (m j : ℕ) (le : j ≤ m) :
    ∃ t : Term (Fin (m+m)) (Fin 2), t.Valid ∧
      (∀ x, x ∈ t.verts ↔ x.val < j ∨ (m ≤ x.val ∧ x.val < m+j)) ∧
      ∀ x y, t.edge true x y ↔ x.val < j ∧ x.val + m = y.val := by
  induction j with
  | zero =>
    refine ⟨.empty 0,trivial,?_,?_⟩
    · intro x
      exact iff_of_false (by simp [verts]) (by omega)
    · simp [edge]
  | succ j ih =>
    obtain ⟨t,v,s,a⟩ := ih (by omega)
    let l : Fin (m+m) := ⟨j,by omega⟩
    let r : Fin (m+m) := ⟨j+m,by omega⟩
    let u : Term (Fin (m+m)) (Fin 2) := link 0 1 (fork (leaf l 0) (leaf r 1))
    have ne : l ≠ r := fun h => (show j ≠ j+m by omega) (congrArg Fin.val h)
    have good : u.Valid := by simp [u,Valid,verts,ne]
    have mem (x) : x ∈ u.verts ↔ x.val = j ∨ x.val = j+m := by
      simp only [u,verts,mem_union,mem_singleton,← Fin.val_inj,l,r]
    have one (x : Fin (m+m)) : u.color x = 0 ↔ x.val = j := by
      by_cases h : x = l
      · subst x
        simp [u,color,verts,l]
      · have hx : x.val ≠ j := fun e => h (Fin.ext e)
        simp [u,color,verts,h,hx]
    have two (x) (hx : x ∈ u.verts) : u.color x = 1 ↔ x.val = j+m := by
      have := (mem x).mp hx
      by_cases h : x = l
      · subst x
        have no : m ≠ 0 := by omega
        simp [u,color,verts,l,no]
      · have hx' : x.val ≠ j := fun e => h (Fin.ext e)
        simp [u,color,verts,h,this.resolve_left hx']
    refine ⟨fork t u,⟨v,good,?_⟩,?_,?_⟩
    · intro x
      rw [s,mem]; omega
    · intro x
      rw [verts,mem_union,s,mem]; omega
    · intro x y
      have new (hy : y ∈ u.verts) :
          u.edge true x y ↔ x.val = j ∧ y.val = j+m := by
        have e : u.edge true x y ↔ u.color x = 0 ∧ u.color y = 1 := by
          simp [u,edge,rect,color]
        exact e.trans (and_congr (one x) (two y hy))
      rw [edge,a]
      constructor
      · rintro (⟨_,_,z⟩ | ⟨hx,hy,z⟩)
        · omega
        · have := (new hy).mp z
          omega
      · intro z
        by_cases h : x.val < j
        · exact .inl ⟨(s _).mpr (by omega),(s _).mpr (by omega),h,z.2⟩
        have hx := (mem x).mpr (by omega)
        have hy := (mem y).mpr (by omega)
        exact .inr ⟨hx,hy,(new hy).mpr (by omega)⟩

theorem two (d : Bool) {m : ℕ} (pos : 0 < m) : width d (diagram m) = 2 := by
  obtain ⟨t,v,s,a⟩ := pairs m m le_rfl
  have directed : t.Presents true (Covers (diagram m).code.rel) :=
    ⟨v,fun x => (s x).mpr (by omega),fun x y => (a x y).trans (arcs x y).symm⟩
  have pres : t.Presents d (target d (diagram m)) := by
    cases d
    · exact Flat.forget directed
    · exact directed
  refine Nat.le_antisymm (((Profiles.original_spec d _).2.1 _).mp ⟨t,pres⟩) ?_
  obtain ⟨u,ok,_⟩ := (Profiles.original_spec d (diagram m)).2.2
  obtain ⟨_,_,⟨x,hx,y,hy,e⟩,le⟩ := first_contact (Cuts.no_loop d (diagram m)) (reduced d m)
    ok.context (guided_of_all (D := fun _ => True) (fun _ => trivial) u)
    (by rw [eq_univ_of_forall ok.2.1]; exact contact d pos)
  by_contra! bad
  have eq := card_le_one.mp (le.trans (by omega)) x hx y hy
  subst y
  exact Cuts.no_loop d (diagram m) x e

theorem no_bound (d : Bool) (g : ℕ → ℕ) :
    ∃ p, width d p = 2 ∧ ¬ AdmitsOn d p (natural p) (g (width d p)) := by
  let m := g 2 + 1
  have pos : 0 < m := Nat.succ_pos _
  refine ⟨diagram m,two d pos,?_⟩
  rw [two d pos]
  intro h
  have := interval_lower pos h
  unfold m at this
  omega

end HasseJump.Clique.Search.Exterior.Matching
