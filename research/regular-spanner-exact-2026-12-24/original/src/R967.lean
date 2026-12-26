import HubEndpointCheck
open HubEndpointCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedR967 : rows 967 967=true := by decide +kernel
#print axioms checkedR967
