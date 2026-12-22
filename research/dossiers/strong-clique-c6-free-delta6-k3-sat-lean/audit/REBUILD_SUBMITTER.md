# Submitting session's clean rebuild (2026-11-30, ~04:45 PST)
Command: `python3 lean/replay_d6.py --lean <lean v4.33.1> --mathlib-path <Mathlib LEAN_PATH> --src <copy of lean/> --out <empty dir>
--manifest certs/LRAT_MANIFEST.tsv --lrat-xz-dir <dir of the 392 .lrat.xz> --cake <cake_lpr>` (lean and cake_lpr wrapped in the box's
memory-gated runners), from a fresh copy of the sources, into an empty output directory.
- 82/82 modules rc 0; 2 linter warnings (unused variable `hseed_mem` in Core/Reduction.lean:454; no-op `change` in
  E2Bounds_D6.lean:39), no errors.
- .olean hashes vs audit/OLEAN_HASHES_build.sha256: 80/82 identical. The other 2 are exactly the 2 modules with linter warnings;
  Lean stores the warning text with the source path, and the build used a different path. The independent verifier inspected
  the same 2 files byte by byte and found the declarations identical (audit/VERIFY_D6.md §2). All downstream .olean files match.
- 36/36 emitters rc 0; 392/392 emitted CNFs have the sha256 in certs/LRAT_MANIFEST.tsv; 0 extra files.
- 392/392 LRAT proofs: cake_lpr prints "s VERIFIED UNSAT" (checked on the output line, since cake_lpr also exits 0 when it rejects).
- Peak total VmRSS (VmHWM) over the 118 Lean processes: 943 MiB; 0 over 1000 MiB.
- lean/axioms.out is the verbatim #print axioms output of D6/SoundnessC6_D6_Mathlib.lean from this rebuild.
