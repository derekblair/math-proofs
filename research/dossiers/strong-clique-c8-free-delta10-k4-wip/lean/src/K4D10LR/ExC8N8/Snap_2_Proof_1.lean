import K4D10LR.ExC8N8.CNF
import K4D10LR.ExC8N8.DB0_S1
import K4D10LR.ExC8N8.DB0_Proof_1
import K4D10LR.ExC8N8.Snap_2_S1
import K4D10LR.ExC8N8.Chunk_0
import K4D10LR.ExC8N8.Chunk_1

set_option Elab.async false

namespace K4D10LR.ExC8N8.Snap_2_Proof_1
open LRATK2

private def epAdds : List (Nat × Clause) := K4D10LR.ExC8N8.Chunk_0.a ++ K4D10LR.ExC8N8.Chunk_1.a
private theorem epAdds_sound : ∀ q ∈ epAdds, Entails K4D10LR.ExC8N8.CNF.cnf q.2 := by
  have hadds_1 : ∀ q ∈ K4D10LR.ExC8N8.Chunk_0.a ++ K4D10LR.ExC8N8.Chunk_1.a, Entails K4D10LR.ExC8N8.CNF.cnf q.2 := by
    intro q hq
    rcases List.mem_append.mp hq with hql | hqr
    · exact K4D10LR.ExC8N8.Chunk_0.a_sound q hql
    · exact K4D10LR.ExC8N8.Chunk_1.a_sound q hqr
  exact hadds_1
set_option maxHeartbeats 0 in set_option maxRecDepth 200000 in
private theorem shard_sub : ClauseDB.isSubset 5 K4D10LR.ExC8N8.Snap_2_S1.shard (ClauseDB.insertShard 4 1 5 K4D10LR.ExC8N8.DB0_S1.shard epAdds) = true := by decide +kernel
theorem shard_sound : DBSound 5 K4D10LR.ExC8N8.CNF.cnf K4D10LR.ExC8N8.Snap_2_S1.shard :=
  dbSound_of_isSubset 5 shard_sub (dbSound_insertShard 4 1 K4D10LR.ExC8N8.DB0_Proof_1.shard_sound epAdds_sound)

end K4D10LR.ExC8N8.Snap_2_Proof_1
