import MathProofs.HasseJump.BagTree

/-! # From separator interfaces to running intersection -/

namespace HasseJump.Frontier.BagTree
open Finset

variable {V : Type} [DecidableEq V] {G : V → V → Prop}
  {D X L R : Finset V} {b : List V} {l r : BagTree V}

/-- Only the root and child bags are used. The routing list is no
longer needed to recognize vertex occurrences or to cover edges. -/
structure CoversRegion (G : V → V → Prop) (T : BagTree V) (D : Finset V) : Prop where
  distinct : ∀ p, (T.look p).Nodup
  inside : ∀ x p, x ∈ T.look p → x ∈ D
  home : ∀ x ∈ D, ∃ p, Home T x p
  edge : ∀ x ∈ D, ∀ y ∈ D, G x y → ∃ p, x ∈ T.look p ∧ y ∈ T.look p

theorem CoversRegion.tip (nd : b.Nodup) (eq : b.toFinset = D) :
    CoversRegion G (.tip b) D := by
  subst D
  constructor
  · rintro (_ | ⟨a,p⟩)
    · exact nd
    · exact List.nodup_nil
  · rintro x (_ | ⟨a,p⟩) hx
    · exact List.mem_toFinset.mpr hx
    · exact False.elim (List.not_mem_nil hx)
  · exact fun _ h => ⟨[],home_tip (List.mem_toFinset.mp h)⟩
  · exact fun _ hx _ hy _ => ⟨[],List.mem_toFinset.mp hx,List.mem_toFinset.mp hy⟩

private theorem join_home (bx : b.toFinset = X) (cover : L ∪ R = D) (meet : L ∩ R ⊆ X)
    (il : CoversRegion G l L) (bl : ∀ x ∈ L ∩ X, x ∈ l.look [])
    (ir : CoversRegion G r R) (br : ∀ x ∈ R ∩ X, x ∈ r.look [])
    (x : V) (hx : x ∈ D) : ∃ p, Home (.fork b l r) x p := by
  have atRoot : x ∈ b ↔ x ∈ X := by rw [← bx,List.mem_toFinset]
  by_cases h : x ∈ X
  · refine ⟨[],home_join (atRoot.mpr h) ?_ ?_⟩
    · intro q hq
      have m := il.inside x q hq
      obtain ⟨_,top⟩ := il.home x m
      exact top.root (bl x (mem_inter.mpr ⟨m,h⟩))
    · intro q hq
      have m := ir.inside x q hq
      obtain ⟨_,top⟩ := ir.home x m
      exact top.root (br x (mem_inter.mpr ⟨m,h⟩))
  rw [← cover,mem_union] at hx
  rcases hx with hl | hr
  · obtain ⟨p,top⟩ := il.home x hl
    refine ⟨false :: p,home_child top (fun _ => rfl) ?_⟩
    rintro (_ | ⟨a,q⟩) hq
    · exact (h (atRoot.mp hq)).elim
    cases a
    · exact ⟨q,rfl⟩
    · exact (h (meet (mem_inter.mpr ⟨hl,ir.inside x q hq⟩))).elim
  · obtain ⟨p,top⟩ := ir.home x hr
    refine ⟨true :: p,home_child top (fun _ => rfl) ?_⟩
    rintro (_ | ⟨a,q⟩) hq
    · exact (h (atRoot.mp hq)).elim
    cases a
    · exact (h (meet (mem_inter.mpr ⟨il.inside x q hq,hr⟩))).elim
    · exact ⟨q,rfl⟩

theorem CoversRegion.fork (nd : b.Nodup) (bx : b.toFinset = X) (xd : X ⊆ D)
    (cover : L ∪ R = D) (meet : L ∩ R ⊆ X)
    (edge : ∀ x ∈ D, ∀ y ∈ D, G x y → (x ∈ L ∧ y ∈ L) ∨ (x ∈ R ∧ y ∈ R))
    (il : CoversRegion G l L) (bl : ∀ x ∈ L ∩ X, x ∈ l.look [])
    (ir : CoversRegion G r R) (br : ∀ x ∈ R ∩ X, x ∈ r.look []) :
    CoversRegion G (.fork b l r) D := by
  refine ⟨?_,?_,join_home bx cover meet il bl ir br,?_⟩
  · rintro (_ | ⟨a,p⟩)
    · exact nd
    cases a
    · exact il.distinct p
    · exact ir.distinct p
  · rintro x (_ | ⟨a,p⟩) h
    · apply xd
      rw [← bx,List.mem_toFinset]
      exact h
    rw [← cover]
    cases a
    · exact mem_union_left _ (il.inside x p h)
    · exact mem_union_right _ (ir.inside x p h)
  · intro x hx y hy e
    rcases edge x hx y hy e with ⟨xl,yl⟩ | ⟨xr,yr⟩
    · obtain ⟨p,hp⟩ := il.edge x xl y yl e
      exact ⟨false :: p,hp⟩
    · obtain ⟨p,hp⟩ := ir.edge x xr y yr e
      exact ⟨true :: p,hp⟩

theorem coverage {s : Schedule V} (h : Regions G s D) : CoversRegion G s.bags D := by
  induction h with
  | leaf nd eq => exact CoversRegion.tip nd eq
  | join nd bx _ xd cover meet edge _ bl _ br il ir =>
    exact CoversRegion.fork nd bx xd cover meet edge il (by rw [look_root]; exact bl)
      ir (by rw [look_root]; exact br)

omit [DecidableEq V] in
theorem size_of_fits {s : Schedule V} {k f : ℕ} (h : s.Fits k f) (p : Path) :
    (s.bags.look p).length ≤ k := by
  induction s generalizing p f with
  | tip b =>
    rw [Schedule.Fits] at h
    cases p
    · exact h.1
    · exact Nat.zero_le _
  | fork b ls l r il ir =>
    rw [Schedule.Fits] at h
    obtain ⟨small,i,j,_,hi,hj⟩ := h
    cases p with
    | nil => exact small
    | cons a p =>
      cases a
      · exact il (f := i) (p := p) hi
      · exact ir (f := j) (p := p) hj

end HasseJump.Frontier.BagTree
