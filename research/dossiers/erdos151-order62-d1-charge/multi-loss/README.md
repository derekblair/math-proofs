# Order 62, one unmarked owner, multiple old-stock deficits

For the isolated 14/14 link types in this dossier, with exactly one
unmarked owner and at least two units of old lone-stock deficit:

- If the unmarked owner is old, only P=21 and total deficit 2 remain.
- If it is a ghost, P≤22. At P=22 there are exactly three survivors
  of the singleton/two-owner support tests (41, 47, 52). They have no
  Cp, no ghost–ghost support edges, and two distinct unit old deficits.

These are reductions, not a clean-set proof for the full host.
The three support-only survivors are neither graphs in the input class
nor counterexamples. They pass every overfull exchange of the restricted
support problem. Larger columns and full host constraints are still
needed. Ghost P21 and old P21/deficit two remain open.

[PROOF.md](PROOF.md) gives the argument and the exchange conditions.
The analytical cuts, support census, compact positive-RUP banks (80
ghost P22 and 188 old P21 deficit-three profiles, plus the small top
banks), and residual support models were independently audited.
Pinned Lean checks the exchange/stock lemmas only; the combinatorial
argument is not end-to-end Lean.

To replay, download the four binary archive parts in this directory
and join in order. Verify SHA-256
`e164adfb60381351e054dfc24f3f920760f179ef1a40328d66367a41b246d74a`.
The 1,092,308-byte archive contains the exact local checker and both
compact indexed certificate banks; no solver or network access required.

```sh
cat many-loss-replay.tar.gz.part{0,1,2,3} > many-loss-replay.tar.gz
sha256sum many-loss-replay.tar.gz
tar -xzf many-loss-replay.tar.gz
bash replay/replay-exact.sh
MATHLIB_ROOT=/path/to/pinned/mathlib4 bash replay/replay-lean.sh
```
