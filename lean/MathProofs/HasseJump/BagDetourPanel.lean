import MathProofs.HasseJump.BagProfileFamily

/-! # Boundaries from a list containing many possible decompositions

The list may mix incompatible candidates. The completeness proof follows
one hidden decomposition. In particular it never treats all pairs in the
list as co-occurrences in a single tree.
-/

namespace HasseJump.Frontier.Exact.Corridor
open HasseTreedepth Param Finset Completion
open Atoms.Incident (Border)
open Slices (part tag names names_mem entries)

abbrev Directory := List (List ℕ)

variable {P : Poset} {k : ℕ} (T : Decomposition (HasseAdj P.code.rel) k)

/-- The input includes the empty row and every subset of each bag. -/
def Covers (W : Directory) : Prop :=
  names P ∅ ∈ W ∧ ∀ i, ∀ B ⊆ T.bag i, names P B ∈ W

theorem listed {W : Directory} (haveAll : Covers T W) {B : Finset (Fin P.code.N)}
    (cl : CliqueOn (Profile.together T) B) : names P B ∈ W := by
  rcases B.eq_empty_or_nonempty with eq | ne
  · rw [eq]
    exact haveAll.1
  obtain ⟨i,sub⟩ := Profile.clique_bag T cl ne
  exact haveAll.2 i B sub

/-- The earlier boundary is also a clique in the same hidden tree. -/
structure Frame (S B : Finset (Fin P.code.N)) : Prop where
  cl : CliqueOn (Profile.together T) B
  sep : Disjoint S B
  fence : Border P S B
  index : ∃ H, CliqueOn (Profile.together T) H ∧ ∃ i ≤ P.code.N, ∃ j ≤ P.code.N,
    ∀ x, x ∈ S ↔ ((x ∉ B ∧ x ∉ H) ∧ (i = P.code.N ∨ tag P H x = i)) ∧ j ≤ tag P B x

theorem root : Frame T univ ∅ := by
  refine ⟨by simp [CliqueOn],by simp,by simp [Border],∅,by simp [CliqueOn],
    P.code.N,le_rfl,0,Nat.zero_le _,?_⟩
  simp

variable {T} {W : Directory} {S B : Finset (Fin P.code.N)}

theorem Frame.key_mem (frame : Frame T S B) (allRows : Covers T W) :
    key S B ∈ District.panel P W := by
  obtain ⟨H,cl,i,hi,j,hj,eq⟩ := frame.index
  refine List.mem_flatMap.mpr ⟨names P B,listed T allRows frame.cl,List.mem_flatMap.mpr
    ⟨names P H,listed T allRows cl,List.mem_flatMap.mpr
      ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hi),
        List.mem_map.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le hj),?_⟩⟩⟩⟩
  have e : (List.range P.code.N).filter (Slices.select P (names P B) (names P H) i j) =
      (row S).map Fin.val := by
    rw [← List.map_coe_finRange_eq_range,List.filter_map,row,listing]
    refine congrArg (List.map Fin.val) (List.filter_congr fun x _ => Bool.eq_iff_iff.mpr ?_)
    simp only [Function.comp_def,Slices.select,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
      Bool.eq_false_iff,ne_eq,decide_eq_true_eq,names_mem,eq,tag]
  rw [entries,e] <;> rfl

/-- Pick the least remaining component label so the right child is
a suffix in the current indexing, without an arbitrary subset key. -/
theorem split (f : Frame T S B) (ne : S.Nonempty) :
    ∃ D ⊆ S, ∃ z ∈ D, ∃ C, z ∈ C ∧ C ⊆ insert z B ∧ Border P D C ∧
      Frame T (D.erase z) C ∧ Frame T (S \ D) B := by
  obtain ⟨a,ma,least⟩ := exists_min_image S (tag P B) ne
  let i := tag P B a
  let D := part P B i
  have hi : i < P.code.N := Slices.tag_lt P B a
  obtain ⟨dn,sub,cross,right⟩ := component f.sep f.fence ma
  obtain ⟨z,mz⟩ := Incidence.Coded.Direct.candidates T f.cl dn
  let C := insert z (contacts P D B)
  obtain ⟨dz,zc,cap,next,dis,left,out⟩ := Completion.step f.sep sub cross mz
  refine ⟨D,sub,z,dz,C,zc,cap,out,⟨next,dis,left,B,f.cl,i,hi.le,0,Nat.zero_le _,?_⟩,
    ⟨f.cl,f.sep.mono_left sdiff_subset,right,?_⟩⟩
  · intro x
    constructor
    · intro m
      obtain ⟨nx,eq⟩ := (Slices.mem_part _ _ _ _).mp (mem_of_mem_erase m)
      exact ⟨⟨⟨fun h => disjoint_left.mp dis m h,nx⟩,.inr eq⟩,Nat.zero_le _⟩
    rintro ⟨⟨⟨nc,nb⟩,w⟩,_⟩
    exact mem_erase.mpr ⟨fun e => nc (e.symm ▸ zc),
      (Slices.mem_part P B i x).mpr ⟨nb,w.resolve_left hi.ne⟩⟩
  obtain ⟨H,cl,t,ht,j,_,idx⟩ := f.index
  have lo : j ≤ i := ((idx a).mp ma).2
  refine ⟨H,cl,t,ht,i+1,hi,fun x => ?_⟩
  constructor
  · intro m
    obtain ⟨sx,nx⟩ := mem_sdiff.mp m
    have diff : tag P B x ≠ i :=
      fun e => nx ((Slices.mem_part P B i x).mpr ⟨disjoint_left.mp f.sep sx,e⟩)
    exact ⟨((idx x).mp sx).1,lt_of_le_of_ne (least x sx) (Ne.symm diff)⟩
  rintro ⟨m,hx⟩
  have lt : i < tag P B x := hx
  exact mem_sdiff.mpr ⟨(idx x).mpr ⟨m,lo.trans lt.le⟩,
    fun p => lt.ne ((Slices.mem_part P B i x).mp p).2.symm⟩

end HasseJump.Frontier.Exact.Corridor
