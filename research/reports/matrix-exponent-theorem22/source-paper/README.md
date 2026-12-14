# Pinned source paper for PR #294

`paper.pdf` is the original 111-page upstream paper at
`openai/math@92b516ef8e2abf66c3db7aa31438d3010bc7956f`, reproduced byte-for-byte
(Git blob `d8fd1a42b9cc685eb564b49aca9e947dccce9fba`).
The complete original TeX source and upstream license are included. All 31
retrieved source/README/license blobs match the pinned GitHub tree.

The verified Lean result in this PR is **Part 1 only**: the finite-slot network
construction and sorting upper bound. Including the source paper does not
verify its full Theorem 2.2, Proposition 2.3, section-4 lower bound, or matrix
multiplication exponent claim. See the repository-root `VERIFY.md` for the
proof evidence and PDF provenance/build status.

`README.upstream.md`, `LICENSE.upstream`, and the 29 files under `build/` are
unmodified upstream artifacts. `provenance.json` and `source-hashes.json`
record their immutable origin. A cached-only local rebuild was attempted;
it stopped at the missing `mathtools.sty` package before producing pages.
The existing pinned upstream PDF supplies the readable paper without installing
or downloading TeX packages. The delivered artifact is the verified existing upstream PDF; the failed local-build attempt is recorded in `VERIFY.md`.

The upstream source's reproduction command is documented in `README.upstream.md`.
