# Replay the first 16,384 production ranks

[Scope and exact result](PRODUCTION.md). Shared immutable source files
were shipped byte-for-byte in the adjacent
[trivial-stabilizer pilot](../tomar-trivial-stabilizer-pilot/);
`./replay.sh` gathers them into a fresh temporary directory and verifies
the original archive hashes before running. No signed-in service,
external package or unpinned file is needed. Use `./replay.sh
--receipts-only` for the cheap linkage and exact scope-digest audit, or
`TOMAR_F3_CROSSCHECK=1 ./replay.sh` to independently reproduce the entire
finite block in both protocols, which can take several minutes and does
not touch the prior receipts. The optional `TOMAR_PILOT_SOURCE` variable
selects an exact local copy of the sibling package.
