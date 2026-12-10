# Order-79 no-clean two-defect core excluded

The conditional (35,33,97) core cannot occur in the order-79 reduction under girth at least ten and no C16. After the preceding medium-contact filter, four of the seven surviving signatures fail immediately: a 000 point needs strong contacts on two distinct lines, but only one strong incidence exists. The remaining three signatures reduce to placing two short, disjoint defect connections among cycles or a path and cycles of zero lines.

All nine cycle-only shapes fail. Of seventeen path-plus-cycle shapes, three admit 152 legal partial placements in total, but none covers the required zero-line adjacencies. Weighted C++ and independently expanded literal-cycle Python replays agree; the partial placements provide nonvacuous controls. This closes the two-defect core, not the one-defect core, all order-79 cases, or the general conjecture. It is not a Lean proof.

Source SHA-256: `d5a843d4a3aba7afa6d835eb09cc1ef601d3cdbb547fdac334ef6e60b47aa3ae`. Unpack in `eg79-two-d-next/` next to `eg79-three-d-worker/` with the previously published uniform packet's `rows.jsonl`. Run `sh replay.sh`; a fresh replay reproduced both checks and the terminal ledger.
