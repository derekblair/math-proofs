import HubEndpointCheck
open HubEndpointCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedR816 : rows 816 816=true := by decide +kernel
#print axioms checkedR816
