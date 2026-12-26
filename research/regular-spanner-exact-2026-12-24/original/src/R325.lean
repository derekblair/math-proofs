import HubEndpointCheck
open HubEndpointCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedR325 : rows 325 327=true := by decide +kernel
#print axioms checkedR325
