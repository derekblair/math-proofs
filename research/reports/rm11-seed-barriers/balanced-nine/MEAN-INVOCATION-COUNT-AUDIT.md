# Independent reconstruction of mean-test calls

For each signed pin, the checker reconstructs its zero Walsh coset
and the remaining capacity U. If q corrections lie off the original
spatial support, its necessary mean quotas are precisely the integers
p with q <= p <= 12-k and threshold + 4p <= U, under this branch's
reduction. Counting that interval separately for each pin reconstructs
the replay's expected number of calls, without relying on replay logs
to decide which quotas to count.

Across 46 completed residues, including complete partitions for charts
54 and 55 and completed parts of charts 49 and 56, the independent audit
reconstructed 14,498,441 test invocations from 13,550,101 emitted pins.
Each per-residue count matched its terminal record exactly. A forged
but internally consistent count and a duplicate residue were rejected.
This checks that the reported invocation counts agree with the pin
constraints. It does not establish invocation identity, validate the
recursive mean predicate, or prove that generation omitted no pins.
Partial residue sets do not constitute chart exclusions.

For each group of same-chart pins, invoke the attached C++ audit just as
in the earlier pin-semantics audit. Append its output to a manifest.
From the continuation workspace, compare against sealed terminal counts:

```sh
python3 compare-derived-test-counts.py derived-test-counts.txt
```
