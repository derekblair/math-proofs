import HubEndpointCheck
open HubEndpointCheck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem checkedR708 : rows 708 708=true := by decide +kernel
#print axioms checkedR708
