import MathProofs.HasseJump.BagActiveBank

/-! # Restoring isolated vertices after the width search

Each omitted vertex costs one singleton tip and one empty fork. No
choice of the retained witness at the core key affects this operation.
-/

namespace HasseJump.Frontier.Exact.Active
open HasseTreedepth Param Finset BagTree

def extra (xs : List ℕ) : Tape :=
  xs.flatMap fun i => [(true,[i]),(false,[])]

def expand (P : Poset) (w : Tape) : Tape := w ++ extra (isolates P)

variable {P : Poset} {k : ℕ} {T : BagTree (Fin P.code.N)}

private theorem addOne {D : Finset (Fin P.code.N)} (sub : support P ⊆ D)
    (h : CoversRegion (HasseAdj P.code.rel) T D) {x : Fin P.code.N} (fresh : x ∉ D) :
    CoversRegion (HasseAdj P.code.rel) (.fork [] T (.tip [x])) (insert x D) := by
  refine CoversRegion.fork (X := ∅) (L := D) (R := {x})
    List.nodup_nil (by simp) (by simp) (by rw [union_comm,singleton_union]) ?_ ?_
    h (by simp) (CoversRegion.tip (by simp) (by simp)) (by simp)
  · intro y hy
    obtain ⟨m,e⟩ := mem_inter.mp hy
    exact (fresh (mem_singleton.mp e ▸ m)).elim
  · intro y _ z _ e
    obtain ⟨a,b⟩ := endpoints P e
    exact .inl ⟨sub a,sub b⟩

private theorem grow (xs : List (Fin P.code.N)) (nd : xs.Nodup)
    (D : Finset (Fin P.code.N)) (sub : support P ⊆ D)
    (fresh : ∀ x ∈ xs, x ∉ D) (all : D ∪ xs.toFinset = univ)
    (h : CoversRegion (HasseAdj P.code.rel) T D)
    (small : ∀ p, (T.look p).length ≤ k+1)
    (len : (write Fin.val T).length = 2*D.card+1) :
    shortBit P k (write Fin.val T ++ extra (xs.map Fin.val)) = true := by
  induction xs generalizing D T with
  | nil =>
    have eq : D = univ := by simpa using all
    subst D
    rw [show extra (([] : List (Fin P.code.N)).map Fin.val) = [] from rfl,
      List.append_nil,shortBit,Bool.and_eq_true,decide_eq_true_eq,within_iff]
    exact ⟨by simpa using len,T,rfl,h,small⟩
  | cons x xs ih =>
    have no := fresh x List.mem_cons_self
    obtain ⟨absent,nd'⟩ := List.nodup_cons.mp nd
    let U := BagTree.fork [] T (.tip [x])
    have cover : CoversRegion (HasseAdj P.code.rel) U (insert x D) := addOne sub h no
    have rest : ∀ y ∈ xs, y ∉ insert x D := by
      intro y hy m
      rcases mem_insert.mp m with rfl | m
      · exact absent hy
      · exact fresh y (List.mem_cons_of_mem x hy) m
    have total : insert x D ∪ xs.toFinset = univ := by
      ext y
      have hy : y ∈ D ∪ (x :: xs).toFinset := by rw [all]; exact mem_univ y
      simp only [mem_union,List.mem_toFinset,List.mem_cons] at hy
      simp only [mem_union,mem_insert,List.mem_toFinset,mem_univ,iff_true]
      tauto
    have bound : ∀ p, (U.look p).length ≤ k+1 := by
      rintro (_ | ⟨a,p⟩)
      · exact Nat.zero_le _
      cases a
      · exact small p
      · cases p
        · exact Nat.succ_le_succ (Nat.zero_le _)
        · exact Nat.zero_le _
    have size : (write Fin.val U).length = 2*(insert x D).card+1 := by
      simp only [U,write,List.length_append,List.length_singleton,len,card_insert_of_notMem no]
      omega
    have pass := ih (T := U) (D := insert x D) nd'
      (fun y m => mem_insert_of_mem (sub m)) rest total cover bound size
    simpa only [U,write,List.map_cons,List.map_nil,extra,List.flatMap_cons,
      List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using pass

theorem expand_pass (h : Witness P k (support P) ∅ T) :
    shortBit P k (expand P (write Fin.val T)) = true := by
  rw [expand,isolates_eq]
  refine grow (P := P) (k := k) (T := T) (row (univ \ support P)) (row_nd _) (support P)
    (fun _ m => m) ?_ ?_ ?_ h.small h.length
  · intro x hx
    rw [← List.mem_toFinset,row_set] at hx
    exact (mem_sdiff.mp hx).2
  · rw [row_set]
    ext x
    by_cases m : x ∈ support P <;> simp [m]
  · simpa using h.full

end HasseJump.Frontier.Exact.Active
