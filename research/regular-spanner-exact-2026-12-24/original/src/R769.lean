import HubEndpointCheck
open HubEndpointCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedR769 : rows 769 769=true := by decide +kernel
#print axioms checkedR769
