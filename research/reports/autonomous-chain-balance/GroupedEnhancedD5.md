# Degree-five closed search

The enhanced grouped method closes D=5 at target 1/3. First exact run: 46,475 visited, 23,362 propagation rejects, 13,192 structural rejects, 9,627 cone prunes (3,184 single, 4,764 two-row, 1,679 multi-row), 1,604,433 ordinary columns, 4,123 grouped fallback calls, 3,829 extra grouped prunes, 2,787,464 grouped normalized columns, 2,790,509 candidate induced orders, 2,825,457 group sign evaluations, depth 5, zero unresolved branches, zero cap hit, no terminal exceptions after the structural filter. This improves the prior unfinished D=5 run at 150,000 nodes. The degree-five class itself is not claimed new (known thin-poset results); this is a stronger exact prefix-certificate route. Full D6 and general conjecture remain open.

Additional deterministic replay checks that every actual grouped column occurs in the candidate superset up to exact positive scaling, not only that the overall counts agree. 42 posets, 234 cuts, 285 actual grouped columns, 3,151 total exact checks. This uses the same ideal DP routine for local and global counts; full independent certificate-only replay and Lean semantic bridge remain pending.

Run `node grouped-enhanced-cone-replay.cjs --D5` and `node grouped-enhanced-cone-candidate-check.cjs`.
