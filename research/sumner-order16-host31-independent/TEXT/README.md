## Order 16, host 31

Run `sh replay.sh` with a C++20 compiler, Node.js, Python 3, GNU coreutils,
and a writable TMPDIR. The capsule is a complete finite replay rather
than a bundled large raw roster. Set JOBS to 1–6; default is 4. The
script independently compares the CSP-pruned and ordinary exact
literal outputs on 360 skeletons, then regenerates all 32 shards,
widens on exactly the declared residuals, compares every pinned
output hash, and reruns the independent census, canonical, roster and
median model audits.

The replay can use several cores for several minutes, up to ~1 GB per
concurrent adaptive worker, and hundreds of MB of scratch disk.
High-water resources depend on Node and the compiler. It does not
need network access, external tool calls, or third party theorem
premises beyond the explicit primary mathematical references in
PROOF.md. This is not a formal Lean certificate. No arbitrary order,
host 30, or downstream deficit-class theorem is claimed here.
