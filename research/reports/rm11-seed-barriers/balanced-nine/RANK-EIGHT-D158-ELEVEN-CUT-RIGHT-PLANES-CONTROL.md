# Same-input timing sample for the three-plane representation

Chart 37, eleven corrections, left-XOR residue 0 of 8, identical
environment flags and compiler settings. Sequential A/B on the
same workspace yielded byte-identical terminal output, and both
versions also reported identical XOR and phase rejection counters.

| Executable | Wall seconds | User CPU seconds |
|---|---:|---:|
| Phase-table baseline | 64.727 | 64.624 |
| Three-plane right counts | 52.897 | 52.717 |

This is about 18% less measured time on one zero-survivor shard,
not an asymptotic result, a repeated benchmark, or a production
substitution. Chart 38 k9 separately exercised retained pins with
identical output. A repeat on a chart with many retained pins is
still needed.
