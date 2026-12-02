import LRATK2.Sound
import K4D10LR.ExC8N8.Snap_12_S0
import K4D10LR.ExC8N8.Snap_12_S1
import K4D10LR.ExC8N8.Snap_12_S2
import K4D10LR.ExC8N8.Snap_12_S3

set_option Elab.async false

namespace K4D10LR.ExC8N8.Snap_12
open LRATK2

def db : ClauseDB := .node none K4D10LR.ExC8N8.Snap_12_S0.shard K4D10LR.ExC8N8.Snap_12_S1.shard K4D10LR.ExC8N8.Snap_12_S2.shard K4D10LR.ExC8N8.Snap_12_S3.shard

end K4D10LR.ExC8N8.Snap_12
