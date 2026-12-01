import json
from pathlib import Path
a=json.loads(Path("INWARD/AUDIT.log").read_text().splitlines()[0])
before=a["previous_order_29_lower_bound"]
high=a["disjoint_order_29_high_inward_raw_words_removed_from_residual"]
multi,single,low=2019975,320560,200214
assert before==4888405760 and high==645637524
assert multi+single==a["remaining_zero_inward"]==2340535
assert low==a["remaining_positive_low_excess"]
assert before+high==a["new_order_29_lower_bound"]
assert before+high+multi+single+low==a["all_order_29_classes"]==5536584033
print("All order-29 raw gaps closed in their stated normalization:",
      [high,multi,single,low],"=>",a["all_order_29_classes"])
