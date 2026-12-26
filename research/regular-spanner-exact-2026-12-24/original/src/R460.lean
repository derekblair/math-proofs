import HubEndpointCheck
open HubEndpointCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedR460 : rows 460 462=true := by decide +kernel
#print axioms checkedR460
