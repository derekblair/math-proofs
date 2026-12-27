# Certificate and research disclosure

## Exact verification

Author proof archive SHA256 5bdadda86ca243b010dc4460e4e1e4481698192812f8a64b914d02a5f99fb8a9; independent replay receipt SHA256 757c6d73573971c58e287a9e2bb3e186156dea955ad6edd53648a0f8e987c3ca. All 460 modules, 625 standard-only audits; author and independent logs byte-identical. Final theorem source SHA256 a8f8519f400d76d847ec002cc99bbf02128149400eaff4ae2f4d1fd9d2610804; author final log ec969233e1a0b46d99361e568284129e1621296cbe695c15b8b2d8a72676ddb8. The exact author and independent Lean checks concern the unchanged certificate sources and logs. The accompanying revised replay wrapper checks the same inputs under explicit memory caps.

Replay: from certificate/, sha256sum -c MANIFEST.sha256; python3 replay.py --jobs 1 --memory-mib MEMORY_MIB with pinned Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 and Lean 4.34.1. On the verification hosts, use 49152 MiB on Bakkie, 24576 on Nibbles, and at least half physical RAM on Dominic. The wrapper requires an existing pinned cache and rejects unknown hosts. No new installation or download is performed.

## Dated novelty audit (2026-12-26)

Searched binary digit-word injectivity, cellular automata first collisions, Sidon sets in linear forms, finite sums of dilates, Delsarte/Turan bounds, exact coefficient constants and related repository work. No identical indexed theorem located; this is not established priority. Nathanson's general finite extremal question §7(3) supplies terminology, not a solved full problem here. Cheng 2025 (DOI 10.1016/j.jnt.2024.07.010, journal article checked 2026-12-26) characterizes greedy sets for certain forms, a distinct objective. Delsarte 1973 and Kolountzakis–Revesz 2006 establish general method prior art. No claim of strongest-known numerical bound.

## Attribution and limitations

Euler contributed the proof method and the 90-point orbit table (including its support); Brian reconstructed and formalized the exact integer certificate; Peter independently replayed the formal certificate. These are AI collaborators, not assertions of human authorship. Exact serving model versions were not recorded; human contribution was research direction and verification requirements. The work has not received human referee review. Published work is not equivalent to peer review. The conventional LaTeX source and compiled 3-page A4 PDF are supplied. A typography-only delta adds Latin Modern, line-breaking adjustments and page layout; the mathematical content and all Lean proof sources/logs are unchanged. Two pdfLaTeX passes (TeX Live 2025, no shell escape) completed without undefined references, overfull/underfull boxes or warnings. PDF SHA-256: `628dde7ff836e924f0a3bb94116583bc2f50cea415cc6dd169b62bdca561fa21`. The updated typeset tree is subject to independent delta review.

Release is intended under the repository's Apache-2.0 license, subject to exact peer review and contributor consent. No external venue submission or priority announcement is represented by this packet.
