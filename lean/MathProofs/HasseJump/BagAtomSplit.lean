import MathProofs.HasseJump.BagAtomKeys

/-! # Splitting without choosing an ancestor orientation

At a left child keep precisely the exterior neighbours and one
vertex of the component. Only the current bag must extend to a
forest bag. The right child retains the old indexing boundary.
-/

namespace HasseJump.Frontier.Exact.Atoms
open HasseTreedepth Param Finset

open Slices (part tag tag_lt mem_part tag_link constant_on)

variable {P : Poset} [DecidableRel (HasseAdj P.code.rel)] {L k : ℕ} {r : Fin P.code.N → Fin P.code.N → Bool}
  {S B : Finset (Fin P.code.N)}

theorem first_part (s : Frame P L r k S B) (ne : S.Nonempty) :
    ∃ i < P.code.N, (part P B i).Nonempty ∧ part P B i ⊆ S ∧
      Frame P L r k (S \ part P B i) B := by
  obtain ⟨a,ha,least⟩ := exists_min_image S (tag P B) ne
  let i := tag P B a
  have hi : i < P.code.N := tag_lt P B a
  have sub : part P B i ⊆ S := by
    intro x hx
    refine (constant_on P B (fun y => y ∈ S) ?_ (show tag P B a = i from rfl)
      ((mem_part _ _ _ _).mp hx).2).mp ha
    intro u _ v e
    rcases e with eq | ⟨⟨nu,nv⟩,edge⟩
    · rw [eq]
    exact ⟨fun m => Classical.byContradiction fun out => nv (s.boundary u m v out edge),
      fun m => Classical.byContradiction fun out => nu (s.boundary v m u out (Or.symm edge))⟩
  have rest (x : Fin P.code.N) :
      x ∈ S \ part P B i ↔ x ∈ S ∧ i+1 ≤ tag P B x := by
    rw [mem_sdiff,mem_part]
    have lo : x ∈ S → i ≤ tag P B x := least x
    have no : x ∈ S → x ∉ B := fun h => disjoint_left.mp s.sep h
    constructor
    · rintro ⟨m,out⟩
      have diff : tag P B x ≠ i := fun e => out ⟨no m,e⟩
      exact ⟨m,lt_of_le_of_ne (lo m) (Ne.symm diff)⟩
    · rintro ⟨m,gt⟩
      have lt : i < tag P B x := gt
      exact ⟨m,fun w => lt.ne w.2.symm⟩
  refine ⟨i,hi,⟨a,(mem_part P B i a).mpr ⟨disjoint_left.mp s.sep ha,rfl⟩⟩,sub,
    ⟨s.here,s.small,s.sep.mono_left sdiff_subset,?_,?_⟩⟩
  · intro x hx y out e
    obtain ⟨m,lo⟩ := (rest x).mp hx
    by_cases sy : y ∈ S
    · have eq := tag_link P B (x := x) (y := y) (.inr
        ⟨⟨disjoint_left.mp s.sep m,disjoint_left.mp s.sep sy⟩,e⟩)
      exact (out ((rest y).mpr ⟨sy,eq ▸ lo⟩)).elim
    exact s.boundary x m y sy e
  · obtain ⟨H,loc,hH,t,ht,j,_,idx⟩ := s.index
    have le : j ≤ i := ((idx a).mp ha).2
    refine ⟨H,loc,hH,t,ht,i+1,hi,fun x => ?_⟩
    rw [rest,idx]
    exact ⟨fun w => ⟨w.1.1,w.2⟩,fun w => ⟨⟨w.1,le.trans ((Nat.le_succ _).trans w.2)⟩,w.2⟩⟩

theorem entrance {w : ℕ} (h : Frontier.Valid (HasseAdj P.code.rel) r w)
    (le : k ≤ L) (room : ∀ C, Local P r C → C.card ≤ k+1)
    (s : Frame P L r k S B) {i : ℕ} (hi : i < P.code.N)
    (ne : (part P B i).Nonempty) :
    ∃ z ∈ part P B i, ∃ C, z ∈ C ∧ C ⊆ insert z B ∧
      Frame P L r k ((part P B i).erase z) C ∧
      ∀ x ∈ part P B i, ∀ y, y ∉ part P B i → HasseAdj P.code.rel x y → y ∈ C := by
  classical
  let D := part P B i
  let E := B.filter fun y => ∃ x ∈ D, HasseAdj P.code.rel x y
  have eb : E ⊆ B := filter_subset _ _
  have dis : Disjoint D E := disjoint_left.mpr fun x hx hy =>
    ((mem_part P B i x).mp hx).1 (eb hy)
  have old : E = ∅ ∨ ∃ p, E ⊆ bag (HasseAdj P.code.rel) r p := by
    rcases s.here.2 with eq | ⟨p,sub⟩
    · exact .inl (eq_empty_iff_forall_notMem.mpr fun x m => notMem_empty x (eq ▸ eb m))
    exact .inr ⟨p,eb.trans sub⟩
  have touch : Touches P D E := fun _ m => (mem_filter.mp m).2
  obtain ⟨z,hz,area,hit⟩ := bridge h (Slices.connected P B i) ne dis (s.here.1.subset eb) touch old
  let C := insert z E
  have zc : z ∈ C := mem_insert_self _ _
  have loc : Local P r C := ⟨area,.inr hit⟩
  have cap : C ⊆ insert z B := by
    intro x mx
    exact mem_insert.mpr ((mem_insert.mp mx).imp_right fun m => eb m)
  have cross (x) (hx : x ∈ D) (y) (out : y ∉ D)
      (e : HasseAdj P.code.rel x y) : y ∈ C := by
    obtain ⟨nx,eq⟩ := (mem_part P B i x).mp hx
    have by' : y ∈ B := by
      by_contra ny
      have same := tag_link P B (x := x) (y := y) (.inr ⟨⟨nx,ny⟩,e⟩)
      exact out ((mem_part P B i y).mpr ⟨ny,same.symm.trans eq⟩)
    exact mem_insert_of_mem (mem_filter.mpr ⟨by',x,hx,e⟩)
  have away (x) (m : x ∈ D.erase z) : x ∉ C := by
    intro cx
    obtain ⟨diff,hx⟩ := mem_erase.mp m
    exact (mem_insert.mp (cap cx)).elim diff ((mem_part P B i x).mp hx).1
  refine ⟨z,hz,C,zc,cap,⟨loc,room C loc,disjoint_left.mpr (fun {x} => away x),?_,?_⟩,cross⟩
  · intro x hx y out e
    by_cases eq : y = z
    · exact eq.symm ▸ zc
    exact cross _ (mem_of_mem_erase hx) y (fun m => out (mem_erase.mpr ⟨eq,m⟩)) e
  · refine ⟨B,s.here,s.small.trans (Nat.succ_le_succ le),i,hi.le,0,Nat.zero_le _,fun x => ?_⟩
    constructor
    · intro m
      obtain ⟨nx,eq⟩ := (mem_part P B i x).mp (mem_of_mem_erase m)
      exact ⟨⟨⟨away x m,nx⟩,.inr eq⟩,Nat.zero_le _⟩
    · rintro ⟨⟨⟨nc,nb⟩,w⟩,_⟩
      exact mem_erase.mpr ⟨fun e => nc (e.symm ▸ zc),
        (mem_part P B i x).mpr ⟨nb,w.resolve_left hi.ne⟩⟩

end HasseJump.Frontier.Exact.Atoms
