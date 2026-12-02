import LRATK2.Sound
import K4D10LR.ExC8N8.CNF_0
import K4D10LR.ExC8N8.CNF_1
import K4D10LR.ExC8N8.CNF_2
import K4D10LR.ExC8N8.CNF_3
import K4D10LR.ExC8N8.CNF_4
import K4D10LR.ExC8N8.CNF_5
import K4D10LR.ExC8N8.CNF_6

set_option Elab.async false

namespace K4D10LR.ExC8N8.CNF
open LRATK2

def cnf : LRATK2.CNF := K4D10LR.ExC8N8.CNF_0.cnf ++ K4D10LR.ExC8N8.CNF_1.cnf ++ K4D10LR.ExC8N8.CNF_2.cnf ++ K4D10LR.ExC8N8.CNF_3.cnf ++ K4D10LR.ExC8N8.CNF_4.cnf ++ K4D10LR.ExC8N8.CNF_5.cnf ++ K4D10LR.ExC8N8.CNF_6.cnf
def core : LRATK2.CNF := K4D10LR.ExC8N8.CNF_0.core ++ K4D10LR.ExC8N8.CNF_1.core ++ K4D10LR.ExC8N8.CNF_2.core ++ K4D10LR.ExC8N8.CNF_3.core ++ K4D10LR.ExC8N8.CNF_4.core ++ K4D10LR.ExC8N8.CNF_5.core ++ K4D10LR.ExC8N8.CNF_6.core

theorem cnf_len : cnf.length = 2768 := by
  simp only [cnf, List.length_append, K4D10LR.ExC8N8.CNF_0.cnf_len, K4D10LR.ExC8N8.CNF_1.cnf_len, K4D10LR.ExC8N8.CNF_2.cnf_len, K4D10LR.ExC8N8.CNF_3.cnf_len, K4D10LR.ExC8N8.CNF_4.cnf_len, K4D10LR.ExC8N8.CNF_5.cnf_len, K4D10LR.ExC8N8.CNF_6.cnf_len]
theorem cnf_head : cnf.head? = some [3, 17, 29, 39, 47, 53, 57, 15] := by
  have hh := K4D10LR.ExC8N8.CNF_0.cnf_head
  cases h0 : K4D10LR.ExC8N8.CNF_0.cnf with
  | nil => rw [h0] at hh; cases hh
  | cons x xs => simp only [cnf, List.append_assoc, h0, List.cons_append, List.head?_cons] at hh ⊢; exact hh
private theorem getLast?_app_cons {α : Type _} (a : List α) (x : α) (xs : List α) :
    (a ++ x :: xs).getLast? = (x :: xs).getLast? := by
  induction a with
  | nil => rfl
  | cons _ a ih => cases a with | nil => rfl | cons _ _ => exact ih
theorem cnf_last : cnf.getLast? = some [56, 287] := by
  have hl := K4D10LR.ExC8N8.CNF_6.cnf_last
  cases hlast : K4D10LR.ExC8N8.CNF_6.cnf with
  | nil => rw [hlast] at hl; cases hl
  | cons x xs => rw [cnf, hlast, getLast?_app_cons, ← hlast]; exact hl
theorem entails_part_0 {c : Clause} (hc : c ∈ K4D10LR.ExC8N8.CNF_0.cnf) : Entails cnf c := by
  apply entails_of_mem
  unfold cnf
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (hc))))))
theorem entails_core_part_0 {c : Clause} (hc : c ∈ K4D10LR.ExC8N8.CNF_0.core) : Entails cnf c :=
  entails_part_0 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_0.core_sub c hc)
theorem entails_part_1 {c : Clause} (hc : c ∈ K4D10LR.ExC8N8.CNF_1.cnf) : Entails cnf c := by
  apply entails_of_mem
  unfold cnf
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc)))))
theorem entails_core_part_1 {c : Clause} (hc : c ∈ K4D10LR.ExC8N8.CNF_1.core) : Entails cnf c :=
  entails_part_1 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_1.core_sub c hc)
theorem entails_part_2 {c : Clause} (hc : c ∈ K4D10LR.ExC8N8.CNF_2.cnf) : Entails cnf c := by
  apply entails_of_mem
  unfold cnf
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc))))
theorem entails_core_part_2 {c : Clause} (hc : c ∈ K4D10LR.ExC8N8.CNF_2.core) : Entails cnf c :=
  entails_part_2 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_2.core_sub c hc)
theorem entails_part_3 {c : Clause} (hc : c ∈ K4D10LR.ExC8N8.CNF_3.cnf) : Entails cnf c := by
  apply entails_of_mem
  unfold cnf
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc)))
theorem entails_core_part_3 {c : Clause} (hc : c ∈ K4D10LR.ExC8N8.CNF_3.core) : Entails cnf c :=
  entails_part_3 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_3.core_sub c hc)
theorem entails_part_4 {c : Clause} (hc : c ∈ K4D10LR.ExC8N8.CNF_4.cnf) : Entails cnf c := by
  apply entails_of_mem
  unfold cnf
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc))
theorem entails_core_part_4 {c : Clause} (hc : c ∈ K4D10LR.ExC8N8.CNF_4.core) : Entails cnf c :=
  entails_part_4 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_4.core_sub c hc)
theorem entails_part_5 {c : Clause} (hc : c ∈ K4D10LR.ExC8N8.CNF_5.cnf) : Entails cnf c := by
  apply entails_of_mem
  unfold cnf
  exact List.mem_append_left _ (List.mem_append_right _ hc)
theorem entails_core_part_5 {c : Clause} (hc : c ∈ K4D10LR.ExC8N8.CNF_5.core) : Entails cnf c :=
  entails_part_5 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_5.core_sub c hc)
theorem entails_part_6 {c : Clause} (hc : c ∈ K4D10LR.ExC8N8.CNF_6.cnf) : Entails cnf c := by
  apply entails_of_mem
  unfold cnf
  exact List.mem_append_right _ hc
theorem entails_core_part_6 {c : Clause} (hc : c ∈ K4D10LR.ExC8N8.CNF_6.core) : Entails cnf c :=
  entails_part_6 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_6.core_sub c hc)
theorem core_entails : ∀ c ∈ core, Entails cnf c := by
  intro c hc
  unfold core at hc
  rcases List.mem_append.mp hc with hc | hcur
  case inr => exact entails_core_part_6 hcur
  rcases List.mem_append.mp hc with hc | hcur
  case inr => exact entails_core_part_5 hcur
  rcases List.mem_append.mp hc with hc | hcur
  case inr => exact entails_core_part_4 hcur
  rcases List.mem_append.mp hc with hc | hcur
  case inr => exact entails_core_part_3 hcur
  rcases List.mem_append.mp hc with hc | hcur
  case inr => exact entails_core_part_2 hcur
  rcases List.mem_append.mp hc with hc | hcur
  case inr => exact entails_core_part_1 hcur
  exact entails_core_part_0 hc

end K4D10LR.ExC8N8.CNF
