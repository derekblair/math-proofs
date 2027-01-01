import URMPostorderGraphTyped

/-!
First-hit competition for signed objectives. Every survivor is an
actual proposal. Each proposal has a survivor of at least its value
at the same key. Neither statement needs a lower bound on scores.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Winners
open Typed
variable {K : Type} [DecidableEq K] {t : Nat} (a : Algebra K Int t)

private theorem keys (k : K) (x : K × Int) (xs : Rows K Int) :
    k ∈ (put a x xs).map Prod.fst ↔ k = x.1 ∨ k ∈ xs.map Prod.fst := by
  induction xs with
  | nil => simp [put]
  | cons y ys ih =>
    rw [put]
    split
    · rename_i e
      simp only [List.map_cons,List.mem_cons,e,or_self_left]
    · rw [List.map_cons,List.mem_cons,ih,List.map_cons,List.mem_cons,or_left_comm]

private theorem distinct_put (x : K × Int) (xs : Rows K Int)
    (nd : (xs.map Prod.fst).Nodup) : ((put a x xs).map Prod.fst).Nodup := by
  induction xs with
  | nil => simp [put]
  | cons y ys ih =>
    rw [put]
    split
    · exact nd
    · rename_i ne
      rw [List.map_cons,List.nodup_cons] at nd ⊢
      exact ⟨fun h => ((keys a y.1 x ys).mp h).elim (fun e => ne e.symm) nd.1,ih nd.2⟩

theorem distinct (xs : Rows K Int) : ((collect a xs).map Prod.fst).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih => exact distinct_put a x (collect a xs) ih

theorem read (xs : Rows K Int) (nd : (xs.map Prod.fst).Nodup) (k : K) (v : Int) :
    probe k xs = some v ↔ (k,v) ∈ xs := by
  induction xs with
  | nil => simp [probe]
  | cons x xs ih =>
    obtain ⟨q,z⟩ := x
    rw [List.map_cons,List.nodup_cons] at nd
    by_cases eq : q = k
    · subst q
      have miss : (k,v) ∉ xs := fun m => nd.1 (List.mem_map.mpr ⟨_,m,rfl⟩)
      simp [probe,miss,eq_comm]
    · simp [probe,eq,Ne.symm eq,ih nd.2]

theorem lookup (xs : Rows K Int) (k : K) (v : Int) :
    probe k (collect a xs) = some v ↔ (k,v) ∈ collect a xs :=
  read _ (distinct a xs) k v

variable (h : ∀ x y, a.best x y = max x y)
include h

private theorem original (x : K × Int) (xs : Rows K Int) : put a x xs ⊆ x::xs := by
  induction xs with
  | nil => exact fun _ m => m
  | cons y ys ih =>
    intro z m
    rw [put] at m
    split at m
    · rename_i eq
      rcases List.mem_cons.mp m with rfl|m
      · rw [h,Int.max_def]
        split
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [← eq]
          exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)
    · rcases List.mem_cons.mp m with rfl|m
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp (ih m) with rfl|m
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)

theorem subset (xs : Rows K Int) : collect a xs ⊆ xs := by
  induction xs with
  | nil => exact fun _ m => m
  | cons x xs ih =>
    intro y m
    rcases List.mem_cons.mp (original a h x (collect a xs) m) with rfl|m
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih m)

private theorem promote (x : K × Int) (xs : Rows K Int) {k : K} {v : Int}
    (m : (k,v) ∈ x::xs) : ∃ z, (k,z) ∈ put a x xs ∧ v ≤ z := by
  induction xs with
  | nil => exact ⟨v,m,Int.le_refl _⟩
  | cons y ys ih =>
    rw [put]
    split
    · rename_i eq
      rw [h]
      rcases List.mem_cons.mp m with e|m
      · have key : k = y.1 := (congrArg Prod.fst e).trans eq
        have val : v = x.2 := congrArg Prod.snd e
        rw [key,val]
        exact ⟨_,List.mem_cons_self,Int.le_max_left _ _⟩
      rcases List.mem_cons.mp m with e|m
      · rw [show k = y.1 from congrArg Prod.fst e,show v = y.2 from congrArg Prod.snd e]
        exact ⟨_,List.mem_cons_self,Int.le_max_right _ _⟩
      exact ⟨v,List.mem_cons_of_mem _ m,Int.le_refl _⟩
    · by_cases e : (k,v) = y
      · exact ⟨v,List.mem_cons.mpr (.inl e),Int.le_refl _⟩
      have m' : (k,v) ∈ x::ys := List.mem_cons.mpr ((List.mem_cons.mp m).imp_right
        (fun hy => (List.mem_cons.mp hy).resolve_left e))
      obtain ⟨z,hz,le⟩ := ih m'
      exact ⟨z,List.mem_cons_of_mem _ hz,le⟩

theorem dominates (xs : Rows K Int) {k : K} {v : Int} (m : (k,v) ∈ xs) :
    ∃ z, (k,z) ∈ collect a xs ∧ v ≤ z := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp m with e|m
    · exact promote a h x (collect a xs) (List.mem_cons.mpr (.inl e))
    obtain ⟨u,hu,le⟩ := ih m
    obtain ⟨z,hz,ge⟩ := promote a h x (collect a xs) (List.mem_cons_of_mem _ hu)
    exact ⟨z,hz,Int.le_trans le ge⟩

end URMBitRun.Graph.Winners

#print axioms URMBitRun.Graph.Winners.distinct
#print axioms URMBitRun.Graph.Winners.read
#print axioms URMBitRun.Graph.Winners.lookup
#print axioms URMBitRun.Graph.Winners.subset
#print axioms URMBitRun.Graph.Winners.dominates
