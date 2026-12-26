import HubEndpointCheck
open HubEndpointCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedR51 : rows 51 60=true := by decide +kernel
#print axioms checkedR51
