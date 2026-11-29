# One-unmark scoped proof bundle

The archive contains the written proof, corrected certificate banks,
dependency excerpts, and clean verification receipts for the isolated
order-62 14/14 source with exactly one unmarked owner and old known lone
counts all four or one three. It certifies a capacity-safe receiver
charge, not the full order-62 result or an end-to-end Lean proof.

Decode and replay:

```sh
cat one-unmark-part-* > one-unmark-bundle.tar.gz.b64
sha256sum -c one-unmark-bundle.tar.gz.b64.sha256
mkdir one-unmark-replay
base64 -d one-unmark-bundle.tar.gz.b64 | tar -xz -C one-unmark-replay
cd one-unmark-replay
sha256sum -c SHA256SUMS
bash replay-exact.sh
MATHLIB_ROOT="$mathlib_checkout" bash replay-lean.sh
```

The archive's README explains the inherited atlas assumptions and
the precise proof scope. Exact verification needs only Python's standard
library. Lean replay needs the pinned Lean 4.34.1 and Mathlib revision
with prebuilt dependencies; it includes the two mixed-capacity tables.

For a readable outline, see SATURATED-AND-SLACK.md (initial
scopes), JOINT22.md (625 decorated P22 / I104 rows), and
GHOST-HIGH.md (P23–25). The archive contains their exact
source filenames and dependencies. The three higher banks
close 236 P23, 222 P24 and 405 P25 decorated branch obligations
after correction of the Cp condition, with all rational
certificates replayed against the corrected model. Both the
solver-free exact replay and the 11 key Lean files passed
after fresh extraction. The sender class would pay a unit
under a shared non-overload policy; existence of such a host
is not excluded. Other unmarked/deficient classes remain.
