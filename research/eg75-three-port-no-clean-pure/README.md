# Complete no-clean order-75 branch

[Pure-minus proof](PURE75.md). The order-75 core with all minus lines cubic has only five surviving degree-word rosters after exterior charging. The three rosters with an 001 root are excluded geometrically, including the possibility of no full outside lines. Two short-prefix capacity corrections finish the remaining rosters with strict margins 3 and 1. Run `sha256sum -c SHA256SUMS` and `python3 pure75-control.py | cmp - CONTROL.log`.

The [nonpure packet](../eg75-three-port-no-clean-two-defect/README.md), including the [corrected single-defect proof](../eg75-three-port-no-clean-single-defect/single-d75.md), excludes all 24 nonpure cores. Thus the entire no-clean branch is excluded. The clean branch, the full order-75 arm theorem, and any further separator improvement are not claimed. The integrated proof is not Lean-verified; only separate reusable components have Lean receipts.
