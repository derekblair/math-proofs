import HubEndpointCheck
open HubEndpointCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedR685 : rows 685 686=true := by decide +kernel
#print axioms checkedR685
