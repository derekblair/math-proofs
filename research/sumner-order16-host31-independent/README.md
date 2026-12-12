# Independent order-16 branch atlas in 31-vertex tournaments

Every oriented tree on 16 vertices embeds in every tournament on 31
vertices. The [exact atlas](TEXT/PROOF.md) covers 80,173,179 reversal
classes in the hard seven-to-thirteen-leaf window, and direct bounds
cover the other leaf counts. The exact adaptive fallback verifies
752,173 words at actual host order 31, using 3,858,327 model/tree checks,
with no unresolved case. Its independent whole-roster audit was
regenerated from a fresh source capsule extraction.

The recently reported [Mat host-30 bound](https://zenodo.org/records/24663659)
is stronger. This atlas claims neither a record nor priority; it
provides an independently checked, narrower input without assuming
that result. The [lone-branch application](HIGH-ROW.md) covers that
entire deficit-17 shape for all n≥30, not the other deficit-17 shapes.

Run `bash replay.sh` to regenerate the full native computation. This
is a substantial run; see the exact atlas README for sharding and
temporary disk. It is not an end-to-end Lean proof.
