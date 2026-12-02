import K4D10LR.ExC8N8.CNF
import K4D10LR.ExC8N8.DB0_S3

set_option Elab.async false

namespace K4D10LR.ExC8N8.DB0_Proof_3
open LRATK2

theorem root_entails : ∀ c, some [3, 17, 29, 39, 51, 55, 53, 13] = some c → Entails K4D10LR.ExC8N8.CNF.cnf c := by
  intro c hc; cases hc
  exact K4D10LR.ExC8N8.CNF.entails_core_part_0 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_0.rootVal_3_sub [3, 17, 29, 39, 51, 55, 53, 13] (by decide))
private def ls_0 : List LRATK2.CNF := [K4D10LR.ExC8N8.CNF_0.sl_3_0, K4D10LR.ExC8N8.CNF_1.sl_3_0, K4D10LR.ExC8N8.CNF_2.sl_3_0, K4D10LR.ExC8N8.CNF_3.sl_3_0, K4D10LR.ExC8N8.CNF_4.sl_3_0, K4D10LR.ExC8N8.CNF_5.sl_3_0, K4D10LR.ExC8N8.CNF_6.sl_3_0]
set_option maxHeartbeats 0 in set_option maxRecDepth 200000 in
private theorem q0_eq : ClauseDB.beq 6 K4D10LR.ExC8N8.DB0_S3.q0 (Trie4.ofOptList 4 ([(none : Option Clause)] ++ ls_0.flatten.map some)) = true := by decide +kernel
theorem q0_sound : DBSound 4 K4D10LR.ExC8N8.CNF.cnf K4D10LR.ExC8N8.DB0_S3.q0 := by
  refine dbSound_of_optConcat (fb := 4) (pfx := [(none : Option Clause)]) (ls := ls_0) ?_ ?_ q0_eq
  · intro c hc; rcases List.mem_singleton.mp hc with hnone; cases hnone
  · intro g hg c hcg
    unfold ls_0 at hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact K4D10LR.ExC8N8.CNF.entails_core_part_0 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_0.sub_3_0 c hcg)
    rcases List.mem_cons.mp hg with rfl | hg
    · exact K4D10LR.ExC8N8.CNF.entails_core_part_1 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_1.sub_3_0 c hcg)
    rcases List.mem_cons.mp hg with rfl | hg
    · exact K4D10LR.ExC8N8.CNF.entails_core_part_2 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_2.sub_3_0 c hcg)
    rcases List.mem_cons.mp hg with rfl | hg
    · exact K4D10LR.ExC8N8.CNF.entails_core_part_3 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_3.sub_3_0 c hcg)
    rcases List.mem_cons.mp hg with rfl | hg
    · exact K4D10LR.ExC8N8.CNF.entails_core_part_4 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_4.sub_3_0 c hcg)
    rcases List.mem_cons.mp hg with rfl | hg
    · exact K4D10LR.ExC8N8.CNF.entails_core_part_5 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_5.sub_3_0 c hcg)
    rcases List.mem_singleton.mp hg with rfl
    exact K4D10LR.ExC8N8.CNF.entails_core_part_6 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_6.sub_3_0 c hcg)
private def ls_1 : List LRATK2.CNF := [K4D10LR.ExC8N8.CNF_0.sl_3_1, K4D10LR.ExC8N8.CNF_1.sl_3_1, K4D10LR.ExC8N8.CNF_2.sl_3_1, K4D10LR.ExC8N8.CNF_3.sl_3_1, K4D10LR.ExC8N8.CNF_4.sl_3_1, K4D10LR.ExC8N8.CNF_5.sl_3_1, K4D10LR.ExC8N8.CNF_6.sl_3_1]
set_option maxHeartbeats 0 in set_option maxRecDepth 200000 in
private theorem q1_eq : ClauseDB.beq 6 K4D10LR.ExC8N8.DB0_S3.q1 (Trie4.ofOptList 4 (([] : List (Option Clause)) ++ ls_1.flatten.map some)) = true := by decide +kernel
theorem q1_sound : DBSound 4 K4D10LR.ExC8N8.CNF.cnf K4D10LR.ExC8N8.DB0_S3.q1 := by
  refine dbSound_of_optConcat (fb := 4) (pfx := ([] : List (Option Clause))) (ls := ls_1) ?_ ?_ q1_eq
  · intro c hc; cases hc
  · intro g hg c hcg
    unfold ls_1 at hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact K4D10LR.ExC8N8.CNF.entails_core_part_0 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_0.sub_3_1 c hcg)
    rcases List.mem_cons.mp hg with rfl | hg
    · exact K4D10LR.ExC8N8.CNF.entails_core_part_1 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_1.sub_3_1 c hcg)
    rcases List.mem_cons.mp hg with rfl | hg
    · exact K4D10LR.ExC8N8.CNF.entails_core_part_2 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_2.sub_3_1 c hcg)
    rcases List.mem_cons.mp hg with rfl | hg
    · exact K4D10LR.ExC8N8.CNF.entails_core_part_3 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_3.sub_3_1 c hcg)
    rcases List.mem_cons.mp hg with rfl | hg
    · exact K4D10LR.ExC8N8.CNF.entails_core_part_4 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_4.sub_3_1 c hcg)
    rcases List.mem_cons.mp hg with rfl | hg
    · exact K4D10LR.ExC8N8.CNF.entails_core_part_5 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_5.sub_3_1 c hcg)
    rcases List.mem_singleton.mp hg with rfl
    exact K4D10LR.ExC8N8.CNF.entails_core_part_6 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_6.sub_3_1 c hcg)
private def ls_2 : List LRATK2.CNF := [K4D10LR.ExC8N8.CNF_0.sl_3_2, K4D10LR.ExC8N8.CNF_1.sl_3_2, K4D10LR.ExC8N8.CNF_2.sl_3_2, K4D10LR.ExC8N8.CNF_3.sl_3_2, K4D10LR.ExC8N8.CNF_4.sl_3_2, K4D10LR.ExC8N8.CNF_5.sl_3_2, K4D10LR.ExC8N8.CNF_6.sl_3_2]
set_option maxHeartbeats 0 in set_option maxRecDepth 200000 in
private theorem q2_eq : ClauseDB.beq 6 K4D10LR.ExC8N8.DB0_S3.q2 (Trie4.ofOptList 4 (([] : List (Option Clause)) ++ ls_2.flatten.map some)) = true := by decide +kernel
theorem q2_sound : DBSound 4 K4D10LR.ExC8N8.CNF.cnf K4D10LR.ExC8N8.DB0_S3.q2 := by
  refine dbSound_of_optConcat (fb := 4) (pfx := ([] : List (Option Clause))) (ls := ls_2) ?_ ?_ q2_eq
  · intro c hc; cases hc
  · intro g hg c hcg
    unfold ls_2 at hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact K4D10LR.ExC8N8.CNF.entails_core_part_0 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_0.sub_3_2 c hcg)
    rcases List.mem_cons.mp hg with rfl | hg
    · exact K4D10LR.ExC8N8.CNF.entails_core_part_1 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_1.sub_3_2 c hcg)
    rcases List.mem_cons.mp hg with rfl | hg
    · exact K4D10LR.ExC8N8.CNF.entails_core_part_2 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_2.sub_3_2 c hcg)
    rcases List.mem_cons.mp hg with rfl | hg
    · exact K4D10LR.ExC8N8.CNF.entails_core_part_3 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_3.sub_3_2 c hcg)
    rcases List.mem_cons.mp hg with rfl | hg
    · exact K4D10LR.ExC8N8.CNF.entails_core_part_4 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_4.sub_3_2 c hcg)
    rcases List.mem_cons.mp hg with rfl | hg
    · exact K4D10LR.ExC8N8.CNF.entails_core_part_5 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_5.sub_3_2 c hcg)
    rcases List.mem_singleton.mp hg with rfl
    exact K4D10LR.ExC8N8.CNF.entails_core_part_6 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_6.sub_3_2 c hcg)
private def ls_3 : List LRATK2.CNF := [K4D10LR.ExC8N8.CNF_0.sl_3_3, K4D10LR.ExC8N8.CNF_1.sl_3_3, K4D10LR.ExC8N8.CNF_2.sl_3_3, K4D10LR.ExC8N8.CNF_3.sl_3_3, K4D10LR.ExC8N8.CNF_4.sl_3_3, K4D10LR.ExC8N8.CNF_5.sl_3_3, K4D10LR.ExC8N8.CNF_6.sl_3_3]
set_option maxHeartbeats 0 in set_option maxRecDepth 200000 in
private theorem q3_eq : ClauseDB.beq 6 K4D10LR.ExC8N8.DB0_S3.q3 (Trie4.ofOptList 4 (([] : List (Option Clause)) ++ ls_3.flatten.map some)) = true := by decide +kernel
theorem q3_sound : DBSound 4 K4D10LR.ExC8N8.CNF.cnf K4D10LR.ExC8N8.DB0_S3.q3 := by
  refine dbSound_of_optConcat (fb := 4) (pfx := ([] : List (Option Clause))) (ls := ls_3) ?_ ?_ q3_eq
  · intro c hc; cases hc
  · intro g hg c hcg
    unfold ls_3 at hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact K4D10LR.ExC8N8.CNF.entails_core_part_0 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_0.sub_3_3 c hcg)
    rcases List.mem_cons.mp hg with rfl | hg
    · exact K4D10LR.ExC8N8.CNF.entails_core_part_1 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_1.sub_3_3 c hcg)
    rcases List.mem_cons.mp hg with rfl | hg
    · exact K4D10LR.ExC8N8.CNF.entails_core_part_2 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_2.sub_3_3 c hcg)
    rcases List.mem_cons.mp hg with rfl | hg
    · exact K4D10LR.ExC8N8.CNF.entails_core_part_3 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_3.sub_3_3 c hcg)
    rcases List.mem_cons.mp hg with rfl | hg
    · exact K4D10LR.ExC8N8.CNF.entails_core_part_4 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_4.sub_3_3 c hcg)
    rcases List.mem_cons.mp hg with rfl | hg
    · exact K4D10LR.ExC8N8.CNF.entails_core_part_5 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_5.sub_3_3 c hcg)
    rcases List.mem_singleton.mp hg with rfl
    exact K4D10LR.ExC8N8.CNF.entails_core_part_6 (mem_of_isSubseq K4D10LR.ExC8N8.CNF_6.sub_3_3 c hcg)
theorem shard_sound : DBSound 5 K4D10LR.ExC8N8.CNF.cnf K4D10LR.ExC8N8.DB0_S3.shard :=
  dbSound_node root_entails q0_sound q1_sound q2_sound q3_sound

end K4D10LR.ExC8N8.DB0_Proof_3
