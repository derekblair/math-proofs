import MathProofs.HasseJump.BagProfilePivot
import MathProofs.HasseJump.BagProfileReview

/-! # Direct extraction without completing the co-occurrence graph

The writer gets just the pairs, with no rooting, decomposition edges,
choice of pivots or table of answers to edge-insertion queries.
-/

namespace HasseJump.Frontier.Exact.Incidence.Coded.Direct
open HasseTreedepth Param Finset BagTree Completion Transfer.Traversal
open Atoms.Incident (Border)
open Slices (part tag)
open scoped Classical

variable {P : Poset} {k : ℕ} (T : Decomposition (HasseAdj P.code.rel) k)

theorem candidates {B : Finset (Fin P.code.N)} {i : ℕ}
    (cl : CliqueOn (Profile.together T) B) (ne : (part P B i).Nonempty) :
    (choices P (Profile.together T) (part P B i) B).Nonempty := by
  classical
  have sub : contacts P (part P B i) B ⊆ B := filter_subset _ _
  have hit : CliqueOn (Profile.together T) (contacts P (part P B i) B) :=
    fun x mx y my => cl x (sub mx) y (sub my)
  obtain ⟨z,mz,ok⟩ := Profile.pivot T (Slices.connected P B i) ne hit
    (fun y hy => (mem_filter.mp hy).2)
  exact ⟨z,mem_filter.mpr ⟨mz,ok⟩⟩

theorem subtree {S B : Finset (Fin P.code.N)} (fuel : ℕ)
    (cl : CliqueOn (Profile.together T) B) (sep : Disjoint S B) (fence : Border P S B)
    (room : S.card < fuel) :
    Witness P k S B (Completion.tree P (Profile.together T) fuel S B) := by
  classical
  induction fuel generalizing S B with
  | zero => omega
  | succ j ih =>
    have small := Profile.clique_bound T cl
    by_cases ne : S.Nonempty
    · let D := part P B (tag P B (S.min' ne))
      have info := component sep fence (S.min'_mem ne)
      have sub : D ⊆ S := info.2.1
      have ok : (choices P (Profile.together T) D B).Nonempty := candidates T cl info.1
      let z := (choices P (Profile.together T) D B).min' ok
      let C := insert z (contacts P D B)
      obtain ⟨mz,zc,cap,next,dis,left,cross⟩ :=
        Completion.step sep sub info.2.2.1 ((choices P (Profile.together T) D B).min'_mem ok)
      obtain ⟨count,cover,meet,atLeft,edges⟩ := Slices.parts (G := HasseAdj P.code.rel)
        sep sub mz zc cap (fun x hx y hy e => cross x hx y hy (e.elim id Or.symm))
      change S.card = (D.erase z).card + (S \ D).card + 1 at count
      have hl := ih (S := D.erase z) (B := C) next dis left (by omega)
      have hr := ih (S := S \ D) (B := B) cl
        (sep.mono_left (show S \ D ⊆ S from sdiff_subset)) info.2.2.2 (by omega)
      rw [Completion.tree,dif_pos ne,dif_pos ok]
      refine ⟨?_,rfl,?_,?_⟩
      · refine CoversRegion.fork (X := B) (L := D.erase z ∪ C) (R := (S \ D) ∪ B)
          (row_nd B) (row_set B) subset_union_right cover meet edges hl.full ?_ hr.full ?_
        · intro x hx
          rw [hl.root,← List.mem_toFinset,row_set]
          exact atLeft x hx
        · intro x hx
          rw [hr.root,← List.mem_toFinset,row_set]
          exact (mem_inter.mp hx).2
      · rintro (_ | ⟨a,p⟩)
        · exact (row_length B).le.trans small
        cases a
        · exact hl.small p
        · exact hr.small p
      rw [write,List.length_append,List.length_append,List.length_singleton,hl.length,hr.length]
      omega
    · rw [Completion.tree,dif_neg ne]
      have empty := not_nonempty_iff_eq_empty.mp ne
      subst S
      refine ⟨?_,rfl,?_,?_⟩
      · rw [empty_union]
        exact CoversRegion.tip (row_nd B) (row_set B)
      · rintro (_ | ⟨a,p⟩)
        · exact (row_length B).le.trans small
        · exact Nat.zero_le _
      · simp [write]

theorem write_spec {m : Saved} (eq : current P m = Profile.together T) :
    (Writer.writeTape P m).length = 2*P.code.N+1 ∧
    ∃ t : BagTree (Fin P.code.N), Writer.writeTape P m = write Fin.val t ∧
      BagTree.Valid (HasseAdj P.code.rel) t k := by
  have cert := subtree T (S := univ) (B := ∅) (P.code.N+1)
    (by simp [CliqueOn]) (by simp) (by simp [Border]) (by simp)
  rw [← eq] at cert
  have len : (write Fin.val (Completion.tree P (current P m) (P.code.N+1) univ ∅)).length =
      2*P.code.N+1 := by simpa using cert.length
  rw [Writer.write_eq P m len]
  exact ⟨len,_,rfl,by simpa using cert.full,cert.small⟩

def report (P : Poset) (k : ℕ) (m : Saved) : Solution :=
  (jumpResult P,guess P.code,k,Writer.writeTape P m)

theorem report_checked {m : Saved} {d : Question → Bool}
    (eq : current P m = Profile.together T) (best : k = treewidth (HasseAdj P.code.rel))
    (ok : Correct d) :
    Review.check d (P,report P k m) = ((true,true),true) ∧
    (report P k m).2.2.2.length = 2*P.code.N+1 := by
  obtain ⟨len,t,code,valid⟩ := write_spec T eq
  have upper : width (Writer.writeTape P m) ≤ k := by
    rw [code,width_le]
    exact valid.small
  have real : BagTree.Valid (HasseAdj P.code.rel) t (width (Writer.writeTape P m)) :=
    ⟨valid.full,(width_le Fin.val t _).mp (congrArg width code).ge⟩
  have lower := best.le.trans
    (Nat.sInf_le (s := {i | TreewidthLE (HasseAdj P.code.rel) i}) real.treewidth)
  have hi := (decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1
  refine ⟨(Review.both_iff P _ ok).mpr ⟨?_,rfl,best⟩,len⟩
  rw [solutionBit,Bool.and_eq_true,reportBit_iff]
  exact ⟨jumpResult_checked P,⟨le_antisymm upper lower,t,code,valid⟩,
    ⟨(guess_spec P).1.trans best.ge,best.le.trans hi,len.le⟩,rfl⟩

end HasseJump.Frontier.Exact.Incidence.Coded.Direct
