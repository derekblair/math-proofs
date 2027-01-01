import MathProofs.DyadicRank.MomentKeyTuples

/-! Extend each suffix by a single update for every letter. The
same generator serves both binary partitions and report vectors.
The update count includes the discarded intermediate lists. -/
noncomputable section
namespace DyadicRank.MomentKey
open Finset
variable {I V W : Type}

theorem block_length (xs : List V) (ys : List W) (f : V → W → I) :
    (xs.flatMap fun x => ys.map (f x)).length = xs.length*ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,
      Nat.add_comm]

theorem list_exact [DecidableEq V] (xs : List V) (s : Finset V)
    (hc : ∀ x ∈ s, x ∈ xs) (hl : xs.length = s.card) : xs.Perm s.toList := by
  have ht : s ⊆ xs.toFinset := fun x hx => List.mem_toFinset.mpr (hc x hx)
  have he := eq_of_subset_of_card_le ht (xs.toFinset_card_le.trans_eq hl)
  have hn : ∀ ys : List V, ys.toFinset.card = ys.length → ys.Nodup := by
    intro ys
    induction ys with
    | nil => exact fun _ => List.nodup_nil
    | cons y ys ih =>
      intro h
      rw [List.toFinset_cons,List.length_cons] at h
      have hy : y ∉ ys := by
        intro hm
        rw [insert_eq_of_mem (List.mem_toFinset.mpr hm)] at h
        have := ys.toFinset_card_le
        omega
      rw [card_insert_of_notMem (mt List.mem_toFinset.mp hy)] at h
      exact List.nodup_cons.mpr ⟨hy,ih (Nat.succ.inj h)⟩
  have hn' := hn xs ((congrArg Finset.card he.symm).trans hl.symm)
  refine (List.perm_ext_iff_of_nodup hn' s.nodup_toList).mpr ?_
  intro a
  rw [mem_toList,he,List.mem_toFinset]

variable [DecidableEq I]

def vectors (ys : List V) (v : V) : List I → List (I → V) × ℕ
  | [] => ([fun _ => v],0)
  | i::is =>
    let t := vectors ys v is
    let out := t.1.flatMap fun f => ys.map fun y => Function.update f i y
    (out,t.2+out.length)

theorem vectors_length (ys : List V) (v : V) (xs : List I) :
    (vectors ys v xs).1.length = ys.length^xs.length := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    simp only [vectors,List.length_cons,pow_succ]
    rw [block_length _ ys (fun (f : I → V) y => Function.update f i y),ih]

theorem updates (ys : List V) (v : V) (xs : List I) (hy : 0 < ys.length) :
    (vectors ys v xs).2 ≤ xs.length * (vectors ys v xs).1.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons i is ih =>
    have hl : (vectors ys v is).1.length ≤ (vectors ys v (i::is)).1.length := by
      rw [vectors_length,vectors_length,List.length_cons]
      exact Nat.pow_le_pow_right hy (Nat.le_succ _)
    rw [List.length_cons,Nat.succ_mul]
    exact Nat.add_le_add (ih.trans (Nat.mul_le_mul_left _ hl)) le_rfl

theorem vectors_cover (ys : List V) (v : V) (xs : List I) (f : I → V)
    (hy : ∀ y, y ∈ ys) :
    ∃ g ∈ (vectors ys v xs).1, ∀ i ∈ xs, g i = f i := by
  induction xs with
  | nil => exact ⟨fun _ => v,List.mem_cons_self,fun _ h => (List.not_mem_nil h).elim⟩
  | cons i is ih =>
    obtain ⟨g,hg,he⟩ := ih
    refine ⟨Function.update g i (f i),?_,?_⟩
    · simp only [vectors]
      exact List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨f i,hy _,rfl⟩⟩
    · intro j hj
      by_cases h : j = i
      · subst j
        rw [Function.update_self]
      · rw [Function.update_of_ne h]
        exact he j ((List.mem_cons.mp hj).resolve_left h)

end DyadicRank.MomentKey
