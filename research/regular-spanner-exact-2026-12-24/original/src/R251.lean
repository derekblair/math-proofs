import HubEndpointCheck
open HubEndpointCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedR251 : rows 251 255=true := by decide +kernel
#print axioms checkedR251
