import HubEndpointCheck
open HubEndpointCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedR782 : rows 782 782=true := by decide +kernel
#print axioms checkedR782
