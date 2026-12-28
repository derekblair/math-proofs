import MathProofs.HasseJump.BagPairsKeys

/-! # Retaining the preceding boundary

On a nonempty interior the current boundary is strictly above an
interior vertex, so it cannot contain any of the omitted leaves.
-/

namespace HasseJump.Frontier.Exact.Pairs
open HasseTreedepth Param Finset
open Slices (Frame tag part mem_part tag_lt tag_link constant_on)

variable {P : Poset} {K k : ℕ} {r : Fin P.code.N → Fin P.code.N → Bool}
  {S B : Finset (Fin P.code.N)}

theorem first_part (s : Frame P K k r S B) (loc : Located P K S B) (ne : S.Nonempty) :
    ∃ i < P.code.N, (part P B i).Nonempty ∧ part P B i ⊆ S ∧
      Frame P K k r (S \ part P B i) B ∧ Located P K (S \ part P B i) B := by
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
  obtain ⟨g,hg,bg,good,aux,H,hg',hH,t,ht,j,_,idx⟩ := loc
  have le : j ≤ i := ((idx a).mp ha).2
  have new_index (x) :
      x ∈ S \ part P B i ↔ ((x ∉ B ∧ x ∉ H) ∧ (t = P.code.N ∨ tag P H x = t)) ∧
        i+1 ≤ tag P B x := by
    rw [rest,idx]
    exact ⟨fun w => ⟨w.1.1,w.2⟩,fun w => ⟨⟨w.1,le.trans ((Nat.le_succ _).trans w.2)⟩,w.2⟩⟩
  refine ⟨i,hi,⟨a,(mem_part P B i a).mpr ⟨disjoint_left.mp s.sep ha,rfl⟩⟩,sub,
    ⟨⟨H,hH,t,ht,i+1,hi,new_index⟩,s.small,s.sep.mono_left sdiff_subset,
      fun x hx => s.above x (sdiff_subset hx),?_⟩,
    ⟨g,hg,bg,good.imp_right (fun p => sdiff_subset.trans p),aux,H,hg',hH,t,ht,i+1,hi,new_index⟩⟩
  · intro x hx y out e
    obtain ⟨m,lo⟩ := (rest x).mp hx
    by_cases sy : y ∈ S
    · have eq := tag_link P B (x := x) (y := y) (.inr
        ⟨⟨disjoint_left.mp s.sep m,disjoint_left.mp s.sep sy⟩,e⟩)
      exact (out ((rest y).mpr ⟨sy,eq ▸ lo⟩)).elim
    exact s.boundary x m y sy e

theorem locate_left {i : ℕ} (hi : i < P.code.N) (sub : part P B i ⊆ S)
    (loc : Located P K S B) (size : B.card ≤ K+1)
    (retain : ∀ x ∈ B, ¬ Leaf P K x)
    {z : Fin P.code.N} (hz : z ∈ part P B i)
    {C : Finset (Fin P.code.N)} (zc : z ∈ C) (cap : C ⊆ insert z B) :
    Located P K ((part P B i).erase z) C := by
  let g := Blocks.label P z.val
  have same (x) (hx : x ∈ part P B i) : x ∈ Blocks.group P g := by
    have m : z ∈ Blocks.group P g := (Blocks.mem_group P g z).mpr rfl
    refine (constant_on P B (fun y => y ∈ Blocks.group P g) ?_
      ((mem_part _ _ _ _).mp hz).2 ((mem_part _ _ _ _).mp hx).2).mp m
    intro u _ v e
    rcases e with eq | ⟨_,edge⟩
    · rw [eq]
    rw [Blocks.mem_group,Blocks.mem_group,Blocks.label_edge P edge]
  have old : B ⊆ Blocks.group P g := by
    obtain ⟨d,_,bd,hd,_⟩ := loc
    rcases hd with e | sd
    · exact e.symm ▸ empty_subset _
    have eq : g = d := (Blocks.mem_group P d z).mp (sd (sub hz))
    rw [eq]
    exact bd
  have inside : C ⊆ Blocks.group P g := by
    intro x hx
    exact (mem_insert.mp (cap hx)).elim (fun e => e.symm ▸ same z hz) (fun m => old m)
  refine ⟨g,(Blocks.label_lt P z).le,inside,.inr (fun x m => same x (mem_of_mem_erase m)),
    ⟨z.val,z.isLt.le,fun x hx => (mem_insert.mp (cap hx)).imp
      (congrArg Fin.val) (retain x)⟩,
    B,(fun {x} m => (mem_core P K g x).mpr ⟨old m,retain x m⟩),size,i,hi.le,0,Nat.zero_le _,fun x => ?_⟩
  constructor
  · intro m
    obtain ⟨nx,eq⟩ := (mem_part _ _ _ _).mp (mem_of_mem_erase m)
    have nc : x ∉ C := fun t => (mem_insert.mp (cap t)).elim (mem_erase.mp m).1 nx
    exact ⟨⟨⟨nc,nx⟩,.inr eq⟩,Nat.zero_le _⟩
  · rintro ⟨⟨⟨nc,nb⟩,w⟩,_⟩
    exact mem_erase.mpr ⟨fun e => nc (e.symm ▸ zc),
      (mem_part _ _ _ _).mpr ⟨nb,w.resolve_left hi.ne⟩⟩

end HasseJump.Frontier.Exact.Pairs
