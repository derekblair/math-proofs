"""Independent rooted leaf inventory plus exact order-29 bound arithmetic."""
import json
import math
from collections import defaultdict
from pathlib import Path


def signed_rooted_leaf_inventory(limit):
    # 'attached' counts original leaves in a rooted branch if its root
    # will acquire a parent; 'free' counts leaves with no parent addition.
    attached = {1: {1: 1}}
    free = {1: {1: 1}}
    for n in range(2, limit + 1):
        seen = {(0, 0, 0): 1}  # vertices, attached leaves, child count (capped at 2)
        for child_order in range(1, n):
            for child_leaves, classes in sorted(attached[child_order].items()):
                # A new attachment edge can point either way independently.
                choices = 2 * classes
                stage = defaultdict(int)
                for (vertices, leaves, children), multiplicity in seen.items():
                    upper = (n - 1 - vertices) // child_order
                    for k in range(upper + 1):
                        bundle = math.comb(choices + k - 1, k)
                        stage[vertices + k * child_order,
                              leaves + k * child_leaves,
                              min(2, children + k)] += multiplicity * bundle
                seen = stage
        A, F = defaultdict(int), defaultdict(int)
        for (vertices, leaves, children), multiplicity in seen.items():
            if vertices == n - 1:
                assert children >= 1
                A[leaves] += multiplicity
                F[leaves + int(children == 1)] += multiplicity
        attached[n], free[n] = A, F
    return dict(sorted(free[limit].items()))


leaves = signed_rooted_leaf_inventory(15)
window = sum(leaves[l] for l in range(5, 14))
assert window == 645_637_524
assert sum(leaves[l] for l in range(6, 13)) == 545_626_220
assert leaves[5] + leaves[13] == 100_011_304
prior = {k: int(v) for k, v in json.loads(Path("PRIOR.log").read_text()).items()}
assert prior["cap27"] == window
assert prior["cap28"] == sum(leaves[l] for l in range(6, 13))
N, d, m = 29, 13, 27
assert N == 2 * d + 3 and 2 * N - 3 == 2 * m + 1 == 55
assert d + 2 == 15 and d - 1 == 12
# The two-leaf deletion is separately sufficient, but not needed by the
# simplified construction with the verified one-leaf cap m-1.
assert 28 == m + 1 and 26 == m - 1 and 24 <= m - 1
total = prior["all"] - 36
left = prior["zeroOut"] + prior["lowerResidual"]
proved = total - left
assert total == 5_536_584_033
assert prior["order29"] == total - left - window
assert proved == prior["order29"] + window == 5_534_043_284
assert left == 2_540_749
print(json.dumps({
    "rooted_order_15_inventory_by_unrooted_leaves": leaves,
    "disjoint_order_29_high_inward_raw_words_removed_from_residual": window,
    "all_order_29_classes": total,
    "previous_order_29_lower_bound": prior["order29"],
    "new_order_29_lower_bound": proved,
    "remaining_raw_upper_bound": left,
    "remaining_zero_inward": prior["zeroOut"],
    "remaining_positive_low_excess": prior["lowerResidual"]
}, sort_keys=True))
