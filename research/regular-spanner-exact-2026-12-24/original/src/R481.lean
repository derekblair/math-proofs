import HubEndpointCheck
open HubEndpointCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedR481 : rows 481 483=true := by decide +kernel
#print axioms checkedR481
