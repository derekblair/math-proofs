import MathProofs.HasseJump.Hardness
import MathProofs.HasseJump.Correct

/-! # Collapsing equal rows and columns of a strict order

Each class uses its first vertex as representative. The order on the
representatives reflects covers: an intermediate vertex between any
two original names projects to an intermediate class and conversely.
-/

namespace HasseJump.Clique.Search.Profiles
open HasseTreedepth Param

variable (P : Poset)

def profile (i : ℕ) : List Bool × List Bool :=
  ((List.range P.code.N).map fun j => entry (rowsOf P.code.lt) i j,
   (List.range P.code.N).map fun j => entry (rowsOf P.code.lt) j i)

def same (s t : List Bool × List Bool) := eqB s.1 t.1 && eqB s.2 t.2

theorem same_iff (s t : List Bool × List Bool) : same s t = true ↔ s = t := by
  rw [same,Bool.and_eq_true,eqB_iff,eqB_iff,Prod.ext_iff]

def leader (i : ℕ) :=
  ((List.range P.code.N).filter fun j => same (profile P j) (profile P i)).getD 0 0

theorem leader_spec (x : Fin P.code.N) :
    leader P x.val < P.code.N ∧ profile P (leader P x.val) = profile P x.val := by
  let l := (List.range P.code.N).filter fun j => same (profile P j) (profile P x.val)
  have hit : x.val ∈ l :=
    List.mem_filter.mpr ⟨List.mem_range.mpr x.isLt,(same_iff _ _).mpr rfl⟩
  have first {xs : List ℕ} (h : x.val ∈ xs) : xs.getD 0 0 ∈ xs := by
    cases xs with
    | nil => simp at h
    | cons _ _ => exact List.mem_cons_self
  obtain ⟨bound,eq⟩ := List.mem_filter.mp (first hit)
  exact ⟨List.mem_range.mp bound,(same_iff _ _).mp eq⟩

def roots := (List.range P.code.N).filter fun i => decide (leader P i = i)

theorem roots_mem (i : ℕ) : i ∈ roots P ↔ i < P.code.N ∧ leader P i = i := by
  rw [roots,List.mem_filter,List.mem_range,decide_eq_true_eq]

theorem leader_mem (x : Fin P.code.N) : leader P x.val ∈ roots P := by
  obtain ⟨lt,eq⟩ := leader_spec P x
  apply (roots_mem P _).mpr
  exact ⟨lt,congrArg (fun s => ((List.range P.code.N).filter fun j =>
    same (profile P j) s).getD 0 0) eq⟩

theorem root_mem (i : Fin (roots P).length) : (roots P).getD i.val 0 ∈ roots P := by
  rw [List.getD_eq_getElem _ _ i.isLt]
  exact List.getElem_mem i.isLt

def embed (i : Fin (roots P).length) : Fin P.code.N :=
  ⟨(roots P).getD i.val 0,((roots_mem P _).mp (root_mem P i)).1⟩

def quotient : Poset where
  code := ⟨(roots P).length,fun i j => P.code.lt (embed P i) (embed P j)⟩
  isPoset := by
    show IsStrictOrder _ (fun i j => P.code.rel (embed P i) (embed P j))
    have : IsStrictOrder _ P.code.rel := P.isPoset
    exact { irrefl := fun i => irrefl_of P.code.rel (embed P i)
            trans := fun _ _ _ h g => trans_of P.code.rel h g }

theorem size_le : (quotient P).code.N ≤ P.code.N := by
  change (roots P).length ≤ _
  unfold roots
  exact (List.length_filter_le _ _).trans_eq List.length_range

def project (x : Fin P.code.N) : Fin (quotient P).code.N :=
  ⟨(roots P).idxOf (leader P x.val),idxOf_lt_length (leader_mem P x)⟩

def labels := (List.range P.code.N).map fun i => (roots P).idxOf (leader P i)

theorem labels_length : (labels P).length = P.code.N := by
  rw [labels,List.length_map,List.length_range]

theorem project_val (x : Fin P.code.N) : (project P x).val = (labels P).getD x.val 0 := by
  have lt : x.val < (List.range P.code.N).length := by rw [List.length_range]; exact x.isLt
  rw [labels,getD_map _ _ lt,List.getElem_range] <;> rfl

theorem project_embed (i : Fin (quotient P).code.N) : project P (embed P i) = i := by
  have fixed : leader P (embed P i).val = (embed P i).val :=
    ((roots_mem P _).mp (root_mem P i)).2
  apply Fin.ext
  change (roots P).idxOf (leader P (embed P i).val) = i.val
  rw [fixed]
  have lt : i.val < (roots P).length := i.isLt
  have nd : (roots P).Nodup := List.nodup_range.filter _
  refine idxOf_of_getElem? nd lt ?_
  change (roots P)[i.val]? = some ((roots P).getD i.val 0)
  rw [List.getElem?_eq_getElem lt,List.getD_eq_getElem _ _ lt]

theorem onto : Function.Surjective (project P) :=
  fun i => ⟨embed P i,project_embed P i⟩

theorem project_iff (x y : Fin P.code.N) :
    project P x = project P y ↔ profile P x.val = profile P y.val := by
  constructor
  · intro e
    have h : leader P x.val = leader P y.val :=
      (List.idxOf_inj (leader_mem P x)).mp (congrArg Fin.val e)
    rw [← (leader_spec P x).2,← (leader_spec P y).2,h]
  · intro e
    apply Fin.ext
    change (roots P).idxOf (leader P x.val) = (roots P).idxOf (leader P y.val)
    simp only [leader,e]

theorem same_class (x y : Fin P.code.N) :
    project P x = project P y ↔ ∀ z : Fin P.code.N,
      P.code.lt x z = P.code.lt y z ∧ P.code.lt z x = P.code.lt z y := by
  simp only [project_iff,profile,Prod.mk.injEq]
  constructor
  · rintro ⟨out,inc⟩ z
    have hz := List.mem_range.mpr z.isLt
    have a := List.map_inj_left.mp out z.val hz
    have b := List.map_inj_left.mp inc z.val hz
    rw [entry_rowsOf P.code x.isLt z.isLt,entry_rowsOf P.code y.isLt z.isLt] at a
    rw [entry_rowsOf P.code z.isLt x.isLt,entry_rowsOf P.code z.isLt y.isLt] at b
    exact ⟨a,b⟩
  · intro h
    constructor
    · refine List.map_congr_left fun i hi => ?_
      have lt := List.mem_range.mp hi
      rw [entry_rowsOf P.code x.isLt lt,entry_rowsOf P.code y.isLt lt]
      exact (h ⟨i,lt⟩).1
    · refine List.map_congr_left fun i hi => ?_
      have lt := List.mem_range.mp hi
      rw [entry_rowsOf P.code lt x.isLt,entry_rowsOf P.code lt y.isLt]
      exact (h ⟨i,lt⟩).2

theorem rel_iff (x y : Fin P.code.N) :
    (quotient P).code.rel (project P x) (project P y) ↔ P.code.rel x y := by
  have a := (same_class P _ x).mp (project_embed P (project P x))
  have b := (same_class P _ y).mp (project_embed P (project P y))
  change P.code.lt (embed P (project P x)) (embed P (project P y)) = true ↔ P.code.lt x y = true
  rw [(a _).1,(b x).2]

theorem covers_iff (x y : Fin P.code.N) :
    Covers (quotient P).code.rel (project P x) (project P y) ↔ Covers P.code.rel x y := by
  constructor
  · rintro ⟨e,h⟩
    exact ⟨(rel_iff P x y).mp e,fun z l r =>
      h (project P z) ((rel_iff P x z).mpr l) ((rel_iff P z y).mpr r)⟩
  · rintro ⟨e,h⟩
    refine ⟨(rel_iff P x y).mpr e,?_⟩
    intro i l r
    obtain ⟨z,rfl⟩ := onto P i
    exact h z ((rel_iff P x z).mp l) ((rel_iff P z y).mp r)

end HasseJump.Clique.Search.Profiles
