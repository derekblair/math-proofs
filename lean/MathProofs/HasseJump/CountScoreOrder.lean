import MathProofs.HasseJump.CountCoverCost
import MathProofs.HasseJump.RealizationCost

/-! # Putting binary scores into the order used by the compiler

Refine by the principal downset of each score. The same stable
partitions also occur in vertex recovery. They preserve code size.
-/

namespace HasseJump.CountProgram.Window.Scores
open HasseTreedepth Param

def below (a x : Pair) : Bool :=
  let l := Binary.add x.1 a.2
  let r := Binary.add a.1 x.2
  (Binary.scan l r (Binary.width l r)).2.2

theorem below_iff (a x : Pair) : below a x = true ↔ decode x ≤ decode a := by
  simp only [below,Targets.scan_iff,Binary.value_add,decode]
  omega

def arrange (t : List Pair) := t.foldl (Refinement.splitAtTest below) t

theorem arrange_eq (t : List Pair) (nd : (t.map decode).Nodup) :
    (arrange t).map decode = (support t).sort (· ≤ ·) := by
  have perm : (arrange t).Perm t := Refinement.perm below t t
  have pm := perm.map decode
  have same : support t = ((arrange t).map decode).toFinset := by
    apply Finset.ext
    intro z
    rw [support,List.mem_toFinset,List.mem_toFinset]
    exact pm.mem_iff.symm
  rw [same]
  apply Eq.symm
  apply (List.toFinset_sort (· ≤ ·) (pm.nodup_iff.mpr nd)).mpr
  rw [List.pairwise_map]
  have h := Refinement.sorted below t t (R := fun _ _ => True)
    (List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => trivial)
  refine h.imp_of_mem ?_
  intro x y _ hy cmp
  by_contra bad
  have rev : ∀ a, below a x = true → below a y = true := fun a b =>
    (below_iff a y).mpr ((le_of_not_ge bad).trans ((below_iff a x).mp b))
  have eq := (Refinement.monotone cmp rev).2 y (List.mem_reverse.mpr (perm.mem_iff.mp hy))
  exact bad ((below_iff y x).mp (eq.trans ((below_iff y y).mpr le_rfl)))

theorem pts_arrange {M : CostModel} : PTS M arrange := by
  have test : PTS M fun q : List Pair × Pair × Pair => below q.2.1 q.2.2 :=
    (((Binary.pts_add PTS.snd.snd'.fst' PTS.snd.fst'.snd').pair
      (Binary.pts_add PTS.snd.fst'.fst' PTS.snd.snd'.snd')).comp Binary.pts_scan).snd'.snd'
  exact Refinement.pts_refine (p := fun _ : List Pair => below) test PTS.ident PTS.ident

def ordered (s : Targets.Source) := arrange (covered s)

theorem ordered_eq (s : Targets.Source) :
    (ordered s).map decode =
      (sparse (effective s.1 (Targets.signed s.1.code.N s.2))).sort (· ≤ ·) := by
  have nd : ((covered s).map decode).Nodup := scan_nodup (input s) _
  rw [ordered,arrange_eq _ nd,covered_eq]

theorem ordered_cost (M : CostModel) :
    (∃ t, M.Runs ordered t ∧ PolyIn t measure) ∧
      PolyIn (fun s => csize (ordered s)) measure := by
  obtain ⟨⟨_,gen,time⟩,size⟩ := covered_cost M
  obtain ⟨⟨_,sort,work⟩,out⟩ := pts_arrange (M := M)
  have execute := M.comp gen sort
  exact ⟨⟨_,execute,time.add (PolyIn.comp (f := covered) work size)⟩,
    PolyIn.comp (f := covered) out size⟩

end HasseJump.CountProgram.Window.Scores
