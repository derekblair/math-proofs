import MathProofs.HasseJump.BagAtomLocalContact

/-! # Treewidth is at most the incident cover number

Construct a decomposition directly, without assuming a forest or
any width estimate. The exterior neighbors of the next connected
part inherit at most one missed vertex or start a fresh cover.
-/

namespace HasseJump.Frontier.Exact.Atoms.Incident
open HasseTreedepth Param Finset BagTree
open Slices (part tag mem_part tag_link constant_on)

variable {P : Poset} {S B : Finset (Fin P.code.N)}

def Border (P : Poset) (S B : Finset (Fin P.code.N)) : Prop :=
  ∀ x ∈ S, ∀ y, y ∉ S → HasseAdj P.code.rel x y → y ∈ B

theorem divide (ok : Ready P B) (sep : Disjoint S B) (fence : Border P S B)
    (ne : S.Nonempty) :
    ∃ D ⊆ S, ∃ z ∈ D, ∃ F, z ∈ F ∧ F ⊆ insert z B ∧ Ready P F ∧ Border P D F ∧
      Disjoint (D.erase z) F ∧ Border P (D.erase z) F ∧ Border P (S \ D) B := by
  classical
  obtain ⟨a,ma⟩ := ne
  let i := tag P B a
  let D := part P B i
  have sub : D ⊆ S := by
    intro x hx
    refine (constant_on P B (fun y => y ∈ S) ?_ (show tag P B a = i from rfl)
      ((mem_part _ _ _ _).mp hx).2).mp ma
    intro u _ v e
    rcases e with eq | ⟨⟨nu,nv⟩,edge⟩
    · rw [eq]
    exact ⟨fun m => Classical.byContradiction fun out => nv (fence u m v out edge),
      fun m => Classical.byContradiction fun out => nu (fence v m u out (Or.symm edge))⟩
  have nd : D.Nonempty := ⟨a,(mem_part P B i a).mpr ⟨disjoint_left.mp sep ma,rfl⟩⟩
  let E := B.filter fun y => ∃ x ∈ D, HasseAdj P.code.rel x y
  have eb : E ⊆ B := filter_subset _ _
  have dis := (sep.mono_left sub).mono_right eb
  have touch : Touches P D E := fun _ m => (mem_filter.mp m).2
  obtain ⟨z,mz,ready⟩ := advance ok eb (Slices.connected P B i) nd dis touch
  let F := insert z E
  have zf : z ∈ F := mem_insert_self _ _
  have cap : F ⊆ insert z B := insert_subset (mem_insert_self _ _)
    (fun _ m => mem_insert_of_mem (eb m))
  have cross : Border P D F := by
    intro x hx y out e
    obtain ⟨nx,eq⟩ := (mem_part P B i x).mp hx
    have by' : y ∈ B := by
      by_contra ny
      have same := tag_link P B (x := x) (y := y) (.inr ⟨⟨nx,ny⟩,e⟩)
      exact out ((mem_part P B i y).mpr ⟨ny,same.symm.trans eq⟩)
    exact mem_insert_of_mem (mem_filter.mpr ⟨by',x,hx,e⟩)
  refine ⟨D,sub,z,mz,F,zf,cap,ready,cross,disjoint_left.mpr ?_,?_,?_⟩
  · intro x mx fx
    obtain ⟨diff,hx⟩ := mem_erase.mp mx
    exact (mem_insert.mp fx).elim diff (disjoint_left.mp dis hx)
  · intro x hx y out e
    by_cases eq : y = z
    · exact eq.symm ▸ zf
    exact cross _ (mem_of_mem_erase hx) y (fun m => out (mem_erase.mpr ⟨eq,m⟩)) e
  · intro x hx y out e
    obtain ⟨sx,nx⟩ := mem_sdiff.mp hx
    by_cases sy : y ∈ S
    · have dy : y ∈ D := Classical.byContradiction fun m => out (mem_sdiff.mpr ⟨sy,m⟩)
      exact (mem_insert.mp (cross _ dy _ nx (Or.symm e))).elim
        (fun eq => (nx (eq.symm ▸ mz)).elim)
        (fun m => (disjoint_left.mp sep sx (eb m)).elim)
    exact fence _ sx _ sy e

private theorem atRoot {x : Fin P.code.N} (m : x ∈ B) : x ∈ row B := by
  rw [← List.mem_toFinset,row_set]
  exact m

theorem witness (rounds : ℕ) (ok : Ready P B) (sep : Disjoint S B) (fence : Border P S B)
    (room : S.card < rounds) : ∃ T, Witness P (number P) S B T := by
  induction rounds generalizing S B with
  | zero => omega
  | succ j ih =>
    have small : (row B).length ≤ number P+1 := by rw [row_length]; exact ok.small
    rcases S.eq_empty_or_nonempty with eq | ne
    · subst S
      refine ⟨.tip (row B),?_,rfl,?_,?_⟩
      · rw [empty_union]
        exact CoversRegion.tip (row_nd B) (row_set B)
      · rintro (_ | ⟨a,p⟩)
        · exact small
        · exact Nat.zero_le _
      · simp [write]
    obtain ⟨D,sub,z,mz,F,zf,cap,ready,cross,dis,left,right⟩ := divide ok sep fence ne
    obtain ⟨count,cover,meet,atLeft,edges⟩ := Slices.parts (G := HasseAdj P.code.rel)
      sep sub mz zf cap (fun x hx y hy e => cross x hx y hy (e.elim id Or.symm))
    obtain ⟨l,hl⟩ := ih (S := D.erase z) (B := F) ready dis left (by omega)
    obtain ⟨r,hr⟩ := ih (S := S \ D) (B := B) ok (sep.mono_left sdiff_subset) right (by omega)
    refine ⟨.fork (row B) l r,?_,rfl,?_,?_⟩
    · refine CoversRegion.fork (X := B) (L := D.erase z ∪ F) (R := (S \ D) ∪ B)
        (row_nd B) (row_set B) subset_union_right cover meet edges hl.full ?_ hr.full ?_
      · intro x hx
        rw [hl.root]
        exact atRoot (P := P) (atLeft x hx)
      · intro x hx
        rw [hr.root]
        exact atRoot (P := P) (mem_inter.mp hx).2
    · rintro (_ | ⟨a,p⟩)
      · exact small
      cases a
      · exact hl.small p
      · exact hr.small p
    · rw [write,List.length_append,List.length_append,List.length_singleton,hl.length,hr.length]
      omega

theorem width_le_number (P : Poset) : treewidth (HasseAdj P.code.rel) ≤ number P := by
  have empty : Together P ∅ := by simp [Together]
  obtain ⟨C,sz,cov⟩ := tight_exists empty
  have init : Ready P ∅ := ⟨empty,C,sz,cov,by simp [Almost]⟩
  obtain ⟨T,h⟩ := witness (P := P) (S := univ) (B := ∅) (P.code.N+1) init (by simp) (by simp [Border]) (by simp)
  have valid : BagTree.Valid (HasseAdj P.code.rel) T (number P) :=
    ⟨by simpa using h.full,h.small⟩
  exact Nat.sInf_le (s := {k | TreewidthLE (HasseAdj P.code.rel) k}) valid.treewidth

end HasseJump.Frontier.Exact.Atoms.Incident
