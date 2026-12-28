import MathProofs.HasseJump.BagSlicesKeys

/-! # A canonical component split

The boundary is above every vertex still inside. Splitting off a
component at its highest vertex preserves this stronger condition.
This avoids storing a subset of the current components in a key.
-/

namespace HasseJump.Frontier.Exact.Slices
open HasseTreedepth Param Finset

variable {P : Poset} {K k : ℕ} {r : Fin P.code.N → Fin P.code.N → Bool}
  {S B : Finset (Fin P.code.N)}

structure Frame (P : Poset) (K k : ℕ) (r : Fin P.code.N → Fin P.code.N → Bool)
    (S B : Finset (Fin P.code.N)) : Prop where
  index : Indexed P K S B
  small : B.card ≤ k+1
  sep : Disjoint S B
  above : ∀ x ∈ S, ∀ y ∈ B, r x y
  boundary : ∀ x ∈ S, ∀ y, y ∉ S → HasseAdj P.code.rel x y → y ∈ B

theorem first_part (s : Frame P K k r S B) (ne : S.Nonempty) :
    ∃ i < P.code.N, (part P B i).Nonempty ∧ part P B i ⊆ S ∧
      Frame P K k r (S \ part P B i) B := by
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
    ⟨?_,s.small,s.sep.mono_left sdiff_subset,fun x hx => s.above x (sdiff_subset hx),?_⟩⟩
  · obtain ⟨H,hH,t,ht,j,_,idx⟩ := s.index
    have le : j ≤ i := ((idx a).mp ha).2
    refine ⟨H,hH,t,ht,i+1,hi,fun x => ?_⟩
    rw [rest,idx]
    exact ⟨fun w => ⟨w.1.1,w.2⟩,fun w => ⟨⟨w.1,le.trans ((Nat.le_succ _).trans w.2)⟩,w.2⟩⟩
  · intro x hx y out e
    obtain ⟨m,lo⟩ := (rest x).mp hx
    by_cases sy : y ∈ S
    · have eq := tag_link P B (x := x) (y := y) (.inr
        ⟨⟨disjoint_left.mp s.sep m,disjoint_left.mp s.sep sy⟩,e⟩)
      exact (out ((rest y).mpr ⟨sy,eq ▸ lo⟩)).elim
    exact s.boundary x m y sy e

theorem entrance [DecidableRel (HasseAdj P.code.rel)]
    (h : Frontier.Valid (HasseAdj P.code.rel) r k) (le : k ≤ K)
    (s : Frame P K k r S B) {i : ℕ} (hi : i < P.code.N)
    (ne : (part P B i).Nonempty) (sub : part P B i ⊆ S) :
    ∃ z ∈ part P B i, ∃ C, z ∈ C ∧ C ⊆ insert z B ∧
      Frame P K k r ((part P B i).erase z) C ∧
      ∀ x ∈ part P B i, ∀ y, y ∉ part P B i → HasseAdj P.code.rel x y → y ∈ C := by
  obtain ⟨z,hz,belowZ⟩ := top_connected _ r h (connected P B i) ne
  have up (x) (hx : x ∈ part P B i) : r x z := (mem_filter.mp (belowZ hx)).2
  let C := bag (HasseAdj P.code.rel) r z ∩ insert z B
  have zc : z ∈ C := mem_inter.mpr
    ⟨(Frontier.mem _ _ _ _).mpr ⟨h.1 z,.inl rfl⟩,mem_insert_self _ _⟩
  have cross (x) (hx : x ∈ part P B i) (y) (out : y ∉ part P B i)
      (e : HasseAdj P.code.rel x y) : y ∈ C := by
    obtain ⟨nx,eq⟩ := (mem_part _ _ _ _).mp hx
    have by' : y ∈ B := by
      by_contra ny
      have same := tag_link P B (x := x) (y := y) (.inr ⟨⟨nx,ny⟩,e⟩)
      exact out ((mem_part _ _ _ _).mpr ⟨ny,same.symm.trans eq⟩)
    exact mem_inter.mpr ⟨(Frontier.mem _ _ _ _).mpr
      ⟨s.above z (sub hz) y by',.inr ⟨x,up x hx,.inl e⟩⟩,mem_insert_of_mem by'⟩
  have away (x) (m : x ∈ (part P B i).erase z) : x ∉ C := by
    intro cx
    obtain ⟨diff,hx⟩ := mem_erase.mp m
    exact (mem_insert.mp (mem_inter.mp cx).2).elim diff ((mem_part _ _ _ _).mp hx).1
  refine ⟨z,hz,C,zc,inter_subset_right,⟨?_,(card_le_card inter_subset_left).trans
    (h.2.2.2.2.2 z),disjoint_left.mpr (fun {x} => away x),?_,?_⟩,cross⟩
  · refine ⟨B,s.small.trans (Nat.succ_le_succ le),i,hi.le,0,Nat.zero_le _,fun x => ?_⟩
    constructor
    · intro m
      obtain ⟨nx,eq⟩ := (mem_part _ _ _ _).mp (mem_of_mem_erase m)
      exact ⟨⟨⟨away x m,nx⟩,.inr eq⟩,Nat.zero_le _⟩
    · rintro ⟨⟨⟨nc,nb⟩,w⟩,_⟩
      exact mem_erase.mpr ⟨fun e => nc (e.symm ▸ zc),
        (mem_part _ _ _ _).mpr ⟨nb,w.resolve_left hi.ne⟩⟩
  · intro x hx y hy
    exact h.2.1 x z y (up _ (mem_of_mem_erase hx))
      ((Frontier.mem _ _ _ _).mp (mem_inter.mp hy).1).1
  · intro x hx y out e
    by_cases eq : y = z
    · exact eq.symm ▸ zc
    exact cross _ (mem_of_mem_erase hx) y (fun m => out (mem_erase.mpr ⟨eq,m⟩)) e

end HasseJump.Frontier.Exact.Slices
