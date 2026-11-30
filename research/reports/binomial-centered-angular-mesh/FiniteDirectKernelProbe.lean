
namespace AgrawalIV1
set_option maxHeartbeats 0
set_option maxRecDepth 20000
def directProbePath : List ℕ := [49,98,147,197,246,296,345,395]
theorem directProbeOK : finiteRouteCheckFn 1460 1581 (finiteChoiceMass 1460 1581) 0 395 directProbePath = true := by decide +kernel
#print axioms directProbeOK
end AgrawalIV1
