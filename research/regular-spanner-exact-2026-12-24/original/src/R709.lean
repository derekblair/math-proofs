import HubEndpointCheck
open HubEndpointCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedR709 : rows 709 709=true := by decide +kernel
#print axioms checkedR709
