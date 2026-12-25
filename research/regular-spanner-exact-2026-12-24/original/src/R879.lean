import HubEndpointCheck
open HubEndpointCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedR879 : rows 879 879=true := by decide +kernel
#print axioms checkedR879
