import K4D10LR.ExC8N8.CNF
import K4D10LR.ExC8N8.Snap_8_S0
import K4D10LR.ExC8N8.Snap_8_Proof_0
import K4D10LR.ExC8N8.Snap_12_S0
import K4D10LR.ExC8N8.Chunk_8
import K4D10LR.ExC8N8.Chunk_9
import K4D10LR.ExC8N8.Chunk_10
import K4D10LR.ExC8N8.Chunk_11

set_option Elab.async false

namespace K4D10LR.ExC8N8.Snap_12_Proof_0
open LRATK2

private def epAdds : List (Nat × Clause) := K4D10LR.ExC8N8.Chunk_8.a ++ K4D10LR.ExC8N8.Chunk_9.a ++ K4D10LR.ExC8N8.Chunk_10.a ++ K4D10LR.ExC8N8.Chunk_11.a
private theorem epAdds_sound : ∀ q ∈ epAdds, Entails K4D10LR.ExC8N8.CNF.cnf q.2 := by
  have hadds_9 : ∀ q ∈ K4D10LR.ExC8N8.Chunk_8.a ++ K4D10LR.ExC8N8.Chunk_9.a, Entails K4D10LR.ExC8N8.CNF.cnf q.2 := by
    intro q hq
    rcases List.mem_append.mp hq with hql | hqr
    · exact K4D10LR.ExC8N8.Chunk_8.a_sound q hql
    · exact K4D10LR.ExC8N8.Chunk_9.a_sound q hqr
  have hadds_10 : ∀ q ∈ K4D10LR.ExC8N8.Chunk_8.a ++ K4D10LR.ExC8N8.Chunk_9.a ++ K4D10LR.ExC8N8.Chunk_10.a, Entails K4D10LR.ExC8N8.CNF.cnf q.2 := by
    intro q hq
    rcases List.mem_append.mp hq with hql | hqr
    · exact hadds_9 q hql
    · exact K4D10LR.ExC8N8.Chunk_10.a_sound q hqr
  have hadds_11 : ∀ q ∈ K4D10LR.ExC8N8.Chunk_8.a ++ K4D10LR.ExC8N8.Chunk_9.a ++ K4D10LR.ExC8N8.Chunk_10.a ++ K4D10LR.ExC8N8.Chunk_11.a, Entails K4D10LR.ExC8N8.CNF.cnf q.2 := by
    intro q hq
    rcases List.mem_append.mp hq with hql | hqr
    · exact hadds_10 q hql
    · exact K4D10LR.ExC8N8.Chunk_11.a_sound q hqr
  exact hadds_11
set_option maxHeartbeats 0 in set_option maxRecDepth 200000 in
private theorem shard_sub : ClauseDB.isSubset 5 K4D10LR.ExC8N8.Snap_12_S0.shard (ClauseDB.insertShard 4 0 5 K4D10LR.ExC8N8.Snap_8_S0.shard epAdds) = true := by decide +kernel
theorem shard_sound : DBSound 5 K4D10LR.ExC8N8.CNF.cnf K4D10LR.ExC8N8.Snap_12_S0.shard :=
  dbSound_of_isSubset 5 shard_sub (dbSound_insertShard 4 0 K4D10LR.ExC8N8.Snap_8_Proof_0.shard_sound epAdds_sound)

end K4D10LR.ExC8N8.Snap_12_Proof_0
