import HubEndpointCheck
open HubEndpointCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedR337 : rows 337 339=true := by decide +kernel
#print axioms checkedR337
