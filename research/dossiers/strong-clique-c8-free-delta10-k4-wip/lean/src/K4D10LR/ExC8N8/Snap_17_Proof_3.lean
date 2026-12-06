import K4D10LR.ExC8N8.CNF
import K4D10LR.ExC8N8.Snap_14_S3
import K4D10LR.ExC8N8.Snap_14_Proof_3
import K4D10LR.ExC8N8.Snap_17_S3
import K4D10LR.ExC8N8.Chunk_14
import K4D10LR.ExC8N8.Chunk_15
import K4D10LR.ExC8N8.Chunk_16

set_option Elab.async false

namespace K4D10LR.ExC8N8.Snap_17_Proof_3
open LRATK2

private def epAdds : List (Nat × Clause) := K4D10LR.ExC8N8.Chunk_14.a ++ K4D10LR.ExC8N8.Chunk_15.a ++ K4D10LR.ExC8N8.Chunk_16.a
private theorem epAdds_sound : ∀ q ∈ epAdds, Entails K4D10LR.ExC8N8.CNF.cnf q.2 := by
  have hadds_15 : ∀ q ∈ K4D10LR.ExC8N8.Chunk_14.a ++ K4D10LR.ExC8N8.Chunk_15.a, Entails K4D10LR.ExC8N8.CNF.cnf q.2 := by
    intro q hq
    rcases List.mem_append.mp hq with hql | hqr
    · exact K4D10LR.ExC8N8.Chunk_14.a_sound q hql
    · exact K4D10LR.ExC8N8.Chunk_15.a_sound q hqr
  have hadds_16 : ∀ q ∈ K4D10LR.ExC8N8.Chunk_14.a ++ K4D10LR.ExC8N8.Chunk_15.a ++ K4D10LR.ExC8N8.Chunk_16.a, Entails K4D10LR.ExC8N8.CNF.cnf q.2 := by
    intro q hq
    rcases List.mem_append.mp hq with hql | hqr
    · exact hadds_15 q hql
    · exact K4D10LR.ExC8N8.Chunk_16.a_sound q hqr
  exact hadds_16
set_option maxHeartbeats 0 in set_option maxRecDepth 200000 in
private theorem shard_sub : ClauseDB.isSubset 5 K4D10LR.ExC8N8.Snap_17_S3.shard (ClauseDB.insertShard 4 3 5 K4D10LR.ExC8N8.Snap_14_S3.shard epAdds) = true := by decide +kernel
theorem shard_sound : DBSound 5 K4D10LR.ExC8N8.CNF.cnf K4D10LR.ExC8N8.Snap_17_S3.shard :=
  dbSound_of_isSubset 5 shard_sub (dbSound_insertShard 4 3 K4D10LR.ExC8N8.Snap_14_Proof_3.shard_sound epAdds_sound)

end K4D10LR.ExC8N8.Snap_17_Proof_3
