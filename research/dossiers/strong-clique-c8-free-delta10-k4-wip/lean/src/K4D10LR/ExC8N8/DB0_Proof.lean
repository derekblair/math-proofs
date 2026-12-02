import K4D10LR.ExC8N8.CNF
import K4D10LR.ExC8N8.DB0
import K4D10LR.ExC8N8.DB0_Proof_0
import K4D10LR.ExC8N8.DB0_Proof_1
import K4D10LR.ExC8N8.DB0_Proof_2
import K4D10LR.ExC8N8.DB0_Proof_3

set_option Elab.async false

namespace K4D10LR.ExC8N8.DB0_Proof
open LRATK2

theorem db_sound : DBSound 6 K4D10LR.ExC8N8.CNF.cnf K4D10LR.ExC8N8.DB0.db0 :=
  dbSound_node (fun _ h => by cases h) K4D10LR.ExC8N8.DB0_Proof_0.shard_sound K4D10LR.ExC8N8.DB0_Proof_1.shard_sound K4D10LR.ExC8N8.DB0_Proof_2.shard_sound K4D10LR.ExC8N8.DB0_Proof_3.shard_sound

end K4D10LR.ExC8N8.DB0_Proof
