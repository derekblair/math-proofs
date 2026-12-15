# Forward-fix environment validation

Checked UTC: 2026-12-05T03:55:31.580808+00:00

Read-only inspection on bakkie. No install, fetch, build or mutation of the existing dependency project was performed by this probe.

Mathlib checkout: `/home/derekblair/projects/math/tasks/neon-verify-alpoge-rh-bakkie-20261120/alpoge-rh/.lake/packages/mathlib`

Pin: `0df444a360eaa60ab8c11dca51a86af692955474`

Toolchain: `leanprover/lean4:v4.33.1`

Binary readback: `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`

The probe read each package's actual `git rev-parse HEAD`, checks against Mathlib's committed `lake-manifest.json`, and required empty `git status --porcelain --untracked-files=all` output.

| Package | Actual revision | Git status | Cache directory | .olean files |
|---|---|---|---|---:|
| Cli | `6130a47896ce867c6a4a55373441e59e565bad0f` | clean | absent | 0 |
| batteries | `4488d40d070b9700d4d5a6aa342f0d40c31b2a2d` | clean | present | 192 |
| Qq | `92c15be17b7caf78c2ad767ec40f89052d908d81` | clean | present | 14 |
| aesop | `3448c0bcc5ce01b2d1546e483ec3620e32df3d0e` | clean | present | 132 |
| proofwidgets | `4be2e3d5087eeb272cf5a8853b8f9dd025ef5957` | clean | present | 13 |
| importGraph | `16f02aa7642864af59f1ff0e384a015994db9118` | clean | present | 10 |
| LeanSearchClient | `5f4d51b81cbd3f6b32b156bfad9056621a040404` | clean | present | 4 |
| plausible | `b7eb3304aeae834b12dda98993a37f6a41f6f0bb` | clean | present | 13 |
| mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` | clean | present | 8322 |

The dossier's `gen_setup.parse_lean_imports` was used to traverse the imports from all 33 KGen modules and both audit files. It inspected the existing package and installed stdlib sources without generating setup files.

- Input files: 35
- Distinct modules reached: 2739
- Missing sources: 0
- Missing external .olean files: 0
- Cli modules reached: 0

Cli's build directory is absent, but it is outside the observed dependency closure. The path list retains the normal Lake package entry, which the dossier setup generator skips if absent.

Colon-separated library roots inspected by this probe (the actual replay arguments use these same existing roots in manifest order, omitting the absent Cli directory; see each invocation.json):

```text
/home/derekblair/projects/math/tasks/neon-verify-alpoge-rh-bakkie-20261120/alpoge-rh/.lake/packages/Cli/.lake/build/lib/lean:/home/derekblair/projects/math/tasks/neon-verify-alpoge-rh-bakkie-20261120/alpoge-rh/.lake/packages/batteries/.lake/build/lib/lean:/home/derekblair/projects/math/tasks/neon-verify-alpoge-rh-bakkie-20261120/alpoge-rh/.lake/packages/Qq/.lake/build/lib/lean:/home/derekblair/projects/math/tasks/neon-verify-alpoge-rh-bakkie-20261120/alpoge-rh/.lake/packages/aesop/.lake/build/lib/lean:/home/derekblair/projects/math/tasks/neon-verify-alpoge-rh-bakkie-20261120/alpoge-rh/.lake/packages/proofwidgets/.lake/build/lib/lean:/home/derekblair/projects/math/tasks/neon-verify-alpoge-rh-bakkie-20261120/alpoge-rh/.lake/packages/importGraph/.lake/build/lib/lean:/home/derekblair/projects/math/tasks/neon-verify-alpoge-rh-bakkie-20261120/alpoge-rh/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/derekblair/projects/math/tasks/neon-verify-alpoge-rh-bakkie-20261120/alpoge-rh/.lake/packages/plausible/.lake/build/lib/lean:/home/derekblair/projects/math/tasks/neon-verify-alpoge-rh-bakkie-20261120/alpoge-rh/.lake/packages/mathlib/.lake/build/lib/lean:/home/derekblair/.elan/toolchains/leanprover--lean4---v4.33.1/lib/lean
```

The machine-readable probe results are in `audit/rebuild/environment-validation.json` (dossier-relative).
