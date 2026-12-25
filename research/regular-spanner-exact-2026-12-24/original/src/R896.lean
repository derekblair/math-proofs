import HubEndpointCheck
open HubEndpointCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedR896 : rows 896 896=true := by decide +kernel
#print axioms checkedR896
