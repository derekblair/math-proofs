# Order-79 two-defect guard extension

Of the 27 arithmetic signatures surviving the uniform guard for (35,33,97), 20 are now ruled out by a local contact-capacity bound. The seven remaining signatures are necessary arithmetic patterns, not witnesses. The proof conditions on the order-79 no-clean reduction and the prior uniform roster. In particular, each of these 27 candidates has two disjoint degree-two minus lines whose four endpoints are cubic.

In a strong-free off001 root without a full line, the two halves of one zero branch and the inactive half of the other use three medium contacts. This also spends two otherwise unused contact slots on the uniquely rooted medium-medium line. Full lines force a special medium contact instead. The resulting combined constraint is checked over all 27 exact profiles.

Source SHA-256: `6a1f82a3b311afb8ef30360bc532dbd02f8986870fd2a6ac4f09ef4c562f1f37`. Unpack this archive in `eg79-two-d-worker/` next to `eg79-three-d-worker/`, placing the prior uniform packet's `rows.jsonl` there. Verify `sha256sum -c SOURCE.sha256`, then run `python3 audit.py | cmp - SUMMARY.log`.

Not Lean-verified; this does not close the two-defect core or all order-79 cases.
