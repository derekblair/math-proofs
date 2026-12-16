# Order-77 no-clean baseline receipts

This packet records the exact numerical backbone of the order-77 no-clean case. The grid leaves 37 cores, including 26 nonpure candidates; the baseline nonpure scanner excludes 23 and hands off exactly these three typed residuals: (33,32,93) with 50, (34,32,94) with 19,950, and (35,32,95) with 14,170. The [three-defect](../eg77-no-clean-checkpoints/THREE-DEFECT.md), [two-defect](../eg77-no-clean-two-defect/README.md), and [one-defect](../eg77-no-clean-one-defect-complete/README.md) packets close those residuals.

Archive SHA-256: `ec4be89d3f6735bfc8452c8e8bf8ef75badfa6ed0077179e282533e0804d80d0`. In a cold extraction, `sha256sum -c BASELINE77-SHA256`, `node grid77.js | cmp - GRID77.json`, `node scan77.js | cmp - ROOT-SCAN77-BASE.log`, and `python3 audit-baseline77.py | cmp - BASELINE77-AUDIT.log` all pass. The grid and typed scanner implement the no-clean core constraints; the packet alone is neither the entire theorem nor a Lean proof.
