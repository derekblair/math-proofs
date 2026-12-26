import HubEndpointCheck
open HubEndpointCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedR655 : rows 655 656=true := by decide +kernel
#print axioms checkedR655
