import HubEndpointCheck
open HubEndpointCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedR852 : rows 852 852=true := by decide +kernel
#print axioms checkedR852
