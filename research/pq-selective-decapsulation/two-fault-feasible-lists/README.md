# Two wrongful component returns: smaller exact confirmation lists

See [PROOF.md](PROOF.md) for the complete opaque split-ideal-oracle construction,
scope, arithmetic, negative frontier, and conditional post-quantum proof. The
six-arm degree-two example filters down to at most two feasible pre-keys instead
of checking six profiles, with the same six private operations and same
512-bit ideal pre-key. Five arms at the old dimension have a tight 10-candidate
barrier even for linear MDS alternatives; lowering dimension yields two checks
and a 256-bit ideal pre-key for 31 additional bytes. No practical KEM,
production test, latency, or unconditional two-fault availability is claimed.

Run `sh replay.sh` with Lean 4.27.0 and Python 3. No Mathlib is required.
Set LEAN_BIN if the compiler is not on PATH.
