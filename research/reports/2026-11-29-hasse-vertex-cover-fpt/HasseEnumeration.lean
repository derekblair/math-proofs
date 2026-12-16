import HasseRecovery

/-! Executable finite enumerations. Use the input order on labels,
and test every degree-bounded vector inside the finite coordinate
box. None of these enumerations needs a chosen ordering of a set. -/
namespace HasseCounting.Exec
open HasseVertexCoverFPT CoMoMContraction CoMoMSquareSystem

def core (I : Input) : List (Vertex I) :=
  ((List.finRange I.n).filter (fun x => decide (x ∈ selected I))).map (labels I)

theorem core_perm (I : Input) : (core I).Perm (chosen I).toList := by
  have d : (core I).Nodup :=
    ((List.nodup_finRange I.n).filter _).map (labels I).injective
  apply (List.perm_ext_iff_of_nodup d (chosen I).nodup_toList).mpr
  intro x
  simp [core,chosen]
  exact ⟨fun ⟨a,h,e⟩ => by rw [← e,Equiv.symm_apply_apply]; exact h,
    fun h => ⟨_,h,(labels I).apply_symm_apply x⟩⟩

def candidates (I : Input) : Finset (List (Vertex I)) :=
  (core I).permutations.toFinset.filter (fun l => l.Pairwise (fun a b => ¬ b < a))

theorem candidates_eq (I : Input) : candidates I = orders (chosen I) := by
  ext l
  rw [mem_orders,candidates,Finset.mem_filter,List.mem_toFinset,List.mem_permutations]
  exact and_congr ⟨fun h => h.trans (core_perm I),fun h => h.trans (core_perm I).symm⟩ Iff.rfl

theorem permutations_bound {I : Input} {k : ℕ} (h : hasCoverAtMost I k) :
    (core I).permutations.length ≤ (2*k).factorial := by
  rw [List.length_permutations,(core_perm I).length_eq,Finset.length_toList]
  exact Nat.factorial_le (chosen_le h)

variable {J : Type} [Fintype J] [DecidableEq J]

abbrev Box (J : Type) [Fintype J] (M : ℕ) :=
  {a : J → Fin (M+1) // deg (fun j => (a j).val) ≤ M}

def offsets (M : ℕ) : Box J M ≃ OffsetLE J M where
  toFun a := ⟨fun j => (a.val j).val, a.property⟩
  invFun a := ⟨fun j => ⟨a.val j, Nat.lt_succ_of_le
    ((Finset.single_le_sum (f := a.val) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans a.property)⟩, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[instance_reducible] def offsetEnum (J : Type) [Fintype J] [DecidableEq J] (M : ℕ) :
    Fintype (OffsetLE J M) := Fintype.ofEquiv _ (offsets M)

@[instance_reducible] def belowEnum (J : Type) [Fintype J] [DecidableEq J] : (M : ℕ) → Fintype (OffsetBelow J M)
  | 0 => Fintype.ofIsEmpty
  | M+1 =>
    letI := offsetEnum J M
    Fintype.ofEquiv _ (offsetBelowSucc M).symm

theorem box_bound (M R : ℕ) (h : Fintype.card J ≤ R) :
    Fintype.card (J → Fin (M+1)) ≤ (M+1)^R := by
  classical
  rw [Fintype.card_fun,Fintype.card_fin]
  exact Nat.pow_le_pow_right (by omega) h

end HasseCounting.Exec
