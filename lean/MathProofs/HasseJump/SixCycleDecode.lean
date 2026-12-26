import MathProofs.HasseJump.SixCycleWitness
import MathProofs.HasseJump.SixCycleReduction
import MathProofs.HasseJump.ModulatorReduction

/-! # Reading a minimum feedback vertex set from a numerical extension

Only the first n pairs of indices are queried. The two private pairs
of an arc need not themselves be bumps of the supplied optimum.
-/

namespace HasseJump.SixCycle
open Finset HasseTreedepth URMTreewidth

def deletions (n : ℕ) (w : List ℕ) :=
  (List.range n).filter fun i => !decide (w.idxOf (2*i) + 1 = w.idxOf (2*i+1))

theorem valid_deletions (n : ℕ) (w : List ℕ) :
    Modulator.ValidList n (deletions n w) := by
  have bound : ∀ i ∈ deletions n w, i < n :=
    fun _ hi => List.mem_range.mp (List.mem_filter.mp hi).1
  have nd : (deletions n w).Nodup := List.nodup_range.filter _
  have eq : (deletionSet n (deletions n w)).image Fin.val = (deletions n w).toFinset := by
    ext k
    rw [mem_image,List.mem_toFinset]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact (mem_filter.mp hv).2
    · exact fun hk => ⟨⟨k,bound k hk⟩,mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩
  refine ⟨bound,?_⟩
  rw [← List.toFinset_card_of_nodup nd,← eq,card_image_of_injective _ Fin.val_injective]

private theorem map_position {X Y : Type} [BEq X] [LawfulBEq X] [BEq Y] [LawfulBEq Y]
    (f : X → Y) (inj : Function.Injective f) (w : List X) (v : X) :
    (w.map f).idxOf (f v) = w.idxOf v := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases h : x = v
    · subst x
      simp
    · have ne : f x ≠ f v := fun eq => h (inj eq)
      rw [List.map_cons,List.idxOf_cons_ne _ ne,List.idxOf_cons_ne _ h,ih]

namespace Instance

variable (x : Instance)

theorem read_kept (w : List (Vertex x.graph)) :
    univ \ deletionSet x.n (deletions x.n ((w.map x.numbering).map Fin.val)) =
      kept x.graph w := by
  have idx (i : Vertex x.graph) :
      ((w.map x.numbering).map Fin.val).idxOf (x.numbering i).val = w.idxOf i := by
    rw [map_position Fin.val Fin.val_injective,map_position x.numbering x.numbering.injective]
  ext v
  have lo : (x.numbering (.inl v,false)).val = 2*v.val := rfl
  have hi : (x.numbering (.inl v,true)).val = 2*v.val+1 := rfl
  rw [mem_kept,← idx (.inl v,false),← idx (.inl v,true),lo,hi]
  simp [deletionSet,deletions,v.isLt]

/-- Correctness for any optimal order returned by the target solver. -/
theorem recover {l : List (Fin x.target.N)} (hl : l ∈ minJumpExts (R := x.target.rel) univ) :
    let d := deletions x.n (l.map Fin.val)
    IsInducedDAG x.graph (univ \ deletionSet x.n d) ∧ d.length = dfvs x.graph := by
  obtain ⟨w,hw,rfl⟩ := minJumpExts_equiv (R := rel x.graph) (S := x.target.rel)
    x.numbering (fun i j => (x.rel_number i j).symm) hl
  obtain ⟨dag,best⟩ := project_optimal x.graph hw
  let d := deletions x.n ((w.map x.numbering).map Fin.val)
  have eq : univ \ deletionSet x.n d = kept x.graph w := x.read_kept w
  change IsInducedDAG x.graph (univ \ deletionSet x.n d) ∧ d.length = dfvs x.graph
  rw [eq]
  refine ⟨dag,?_⟩
  have sz := congrArg Finset.card eq
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,best] at sz
  have bd : (deletionSet x.n d).card ≤ x.n := by
    simpa only [Fintype.card_fin] using card_le_univ (deletionSet x.n d)
  have len : d.length = (deletionSet x.n d).card := (valid_deletions _ _).2
  rw [len,dfvs,Fintype.card_fin]
  omega

end Instance
end HasseJump.SixCycle
