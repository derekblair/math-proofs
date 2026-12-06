# Sumner order 17, actual host 32

The source-first package contains a mathematical proof combined with
exact finite verification, including all original degree-one leaf
strata 2 through 16. See PROOF.md and CAPS.md. It does not formalize
the theorem end-to-end in Lean or prove Sumner's full conjecture.

- bash replay.sh checks content hashes, validates every shape against
  an independent exhaustive unsigned census, recomputes the signed
  census, and checks per-stage exact partition ledger.
- bash replay.sh --leaf L regenerates the actual computational
  evidence for one chosen leaf stratum L and checks all generated
  raw/evidence digests. L<=6 and L=16 are analytic. The response
  explicitly separates these from deterministic computed strata.
- bash replay.sh --deep repeats the nine computational strata.
- bash replay.sh --regenerate-skeletons reconstructs every shape
  file independently from the inductive generator and reproduces
  the published n16 census as a cross-check.

Requires C++20 compiler, Node.js 24, Python 3. No external input
downloads or environment secrets. Files produced by the deep
replay go only into a disposable local scratch directory. Proper
component proofs are pinned as mathematical prerequisites in
CAPS.md, with the three old conditional few-leaf capacity sources
included in PROPER-FEWLEAF. No larger-order premise enters.

The light replay verifies the exact shape census and bookkeeping,
not the computation of every signed median witness. Run the
per-stratum replay for those mathematical model evaluations.

A relevant located comparison is Ahmet Tahir Mat's finite-order16
preprint, [Zenodo DOI 10.5281/zenodo.24663659](https://doi.org/10.5281/zenodo.24663659)
(30 Nov 2026, [aiXiv:2611.03526](https://aixiv.online/abs/2611.03526)).
Its computational endpoint is order16; comparison does not assume
its proof or claim exhaustive priority for the present finite result.

The public source packet includes only the pinned SK.sha256 roster
hashes, not the generated multi-megabyte SK2–SK16 text files.
If those files are absent, replay first regenerates and checks
them in a temporary directory from dump-sk.js, then continues.
This adds roughly one to three minutes before light checks on the
reference VM. To reuse a cached roster, unpack the optional
skeleton download and pass its absolute directory as
SUMNER_ROSTER_DIR; every generated or cached shape list is checked
against the same pinned digest before use. The light semantic
tree census then independently matches the entire hashed roster.
