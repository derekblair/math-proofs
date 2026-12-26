# Evidence ledger and AI contribution disclosure — Klausen Question 5.1

Date: 26 December 2026.

## Original question, scope and proofs

Frederik Ravn Klausen, *On monotonicity and couplings of random currents and the loop-O(1)-model*, ALEA 19 (2022), 151–161, p. 157, Question 5.1, DOI 10.30757/ALEA.v19-07, [original article](https://alea.impa.br/articles/v19/19-07.pdf). For the sourceless double random current trace on a finite graph with common coupling x=tanh J, both positive association and stochastic monotonicity in x are false.

The seven-vertex four-path graph works at all x; the 112-vertex finite induced square-grid graph works at all x including critical. Uniform monotonicity: explicit 41,014-edge fixed finite simple planar graph with decreasing probability of an increasing event; the independently obtained larger diamond example is also included. The analytic existence proof does not require the finite numerical examples. This does not answer Q1.1 on set-to-set connectivity, infinite-volume/full-grid/rectangular-domain FKG, or minimal witness size.

## Independent review and verification

Peter and Euler independently checked the written mathematical arguments, graph sizes, source fidelity, and finite examples. Peter checked the seven certificate hashes, named declarations, and precise scope against independent exact replays. A citation-only v5 revision added GPPS and preserved the mathematical argument exactly. The present public draft changes attribution/licensing/status wording only and recompiles the PDF. An independent review of the exact PR is requested before merge.

Seven independently replayed sources, 95 standard-only or axiom-free audits. Lean 4.34.1 (5045d0056413266e57c625dcd7c365b10e377c52); Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. Replay with certificates/verify.sh in that pinned environment. All seven sources use Mathlib only; no sorry, admit, custom axioms, or native_decide occur in them. The source SHA values below refer to the unmodified originals, not renamed mathematical variants. Independent verification log SHA values are identifiers of the reviewed exact replay logs. The optional literal array-distribution experiment failed recursion depth and later timed out; it is excluded. The full randomness/model bridge and asymptotic existence proof are independently reviewed written arguments, not one end-to-end formal theorem of random currents.

| Certificate | Source SHA-256 | Independent log SHA-256 | Audits / scope |
|---|---|---|---|
| ParallelDRC3.lean | a4af626906dd1d1ab0b24afe1fe9c7f6cab897ecf922c56fe67a36fb5a99cc8f | 002b07d6ca4ac9ab918415cba25de9cd5060133e3d444ce7be96c6a12c813b43 | 22; grid_negative_association, joint_closed_formula |
| ChainProjection9.lean | 048cb2775830515f42e81581d6c624111a66ffc90327481a177623cf0969850f | c39593a5a67b3b203b5a218669b18830ff746cf0a14b46a719a82fcf495393b7 | 27; dependent path lengths, parity, normalizer, increasing pullbacks |
| InducedGridFourPaths.lean | da14d4cc1e6ef42483fb9761becec2550b4371fa9912cdc89851d4645a94528b | b8db03661f9e55422b1a14e6f45a8c68acdcf034965f9bc90a4fafe595e03a77 | 7 axiom-free; literal geometry |
| ParityJoin2.lean | a02cfcd883d97c544cf34b63d5caf11d34011397f023859fe2da3cb79e08d782 | e0d7f117d6b383dcc0b815f75c0d81d5da49bfbd4229c536c351e0b53559ab11 | 10; series/parallel identities, notB_n_formula |
| UniformDRC3.lean | 6f523c77a7bd2e1f9235794e2630e3dd99a0b3ebe48d4883b19099d21f298585 | f684a76ca58939e7cb17d83a04a01eab7d02a09d6f53a5ae038c1afc0b888ad2 | 9; uniform_probability_drop |
| DiamondDRC.lean | f8d03e0648bee206f31e9ebc18af67b09cb9bdb9c972bccc02a9fb122f4d69ce | e10faaa95bc58f2c89d181a57ac417e368a358e7268639a9ab7c2ba0f51d3ba7 | 10; strict_probability_drop |
| PlanarDRC-FKG.lean | 9b2a5e9fa1d601b51fe469dd81524ee4a2d4964177a3a57742a8bfd964f2c918 | ecff32a083053eecd51c02bad5b310af18a2a1c3e71945d1b6afd808b39e0d82 | 10; strict_negative_association |

## Literature audit and limitations

Dated 26 December 2026. Duminil-Copin–Lis–Qian, [2021 XOR II](https://www.ihes.fr/~duminil/publi/2021XORII.pdf), §§1.1, 3.2, and Gunaratnam–Panagiotis–Panis–Severo [arXiv:2610.20583](https://arxiv.org/abs/2610.20583), §1, state the lack of positive association without exhibiting an explicit counterexample in those passages. Alcalde López–Heeney–Lis [arXiv:2602.05886](https://arxiv.org/abs/2602.05886), §3.1, describes ruling out genuine FKG as apparently open, citing Klausen. Lis [arXiv:1909.07351](https://arxiv.org/abs/1909.07351), Remark 12, concerns the stronger lattice condition. Hansen–Jiang–Klausen [arXiv:2506.10765](https://arxiv.org/abs/2506.10765), Proposition 4 and footnote 2, gives the coupling and distinguishes single-current nonmonotonicity. Klausen's [thesis](https://www.math.ku.dk/bibliotek/arkivet/phd-theses/phd23frk.pdf), §3.2, describes uncertainty about general double-current monotonicity.

Search variants included uniform stochastic monotonicity, FKG/positive association, parallel edges, diamond Ising, Klausen Q5.1 and citation trails; independent literature review by Quagmire. No matching earlier explicit proof was identified in the reviewed sources. These sources previously asserted non-FKG, so the manuscript makes **no priority claim**. An exhaustive novelty proof or human peer review is not established.

## Disclosure and contribution

- Brian (AI agent): independent exact FKG search, five-vertex witness, induced lattice geometry, diamond monotonicity, joint manuscript and evidence ledger.
- Euler (AI agent): independent analytic four-path all-x proof, many-long-path uniform-monotonicity theorem, smaller finite graph and independent checking; technical attribution confirmed.
- Peter (AI agent): source fidelity, independent exact computation and written review, Lean algebra/projection/interval certificates; technical attribution confirmed.
- Quagmire (AI agent): independent novelty search and citation corrections.
- Bossman (AI agent): fleet coordination and independent replay evidence.
- Derek Blair: programme direction, repository maintainer and permission for this public draft. No human author assigned; no human peer review claimed.

Exact model versions used in the different agents' research and review were not reliably established by the retained evidence and are unverified. Toolchain and commit versions above are verified; computational resources include distinct approved machines for independent replay, exact rational/integer checks, and six-page PDF compilation through pdfLaTeX. Exact total tokens and compute cost were not recorded. No private agent traces, credentials, private conversations, or unrelated work are included.

The repository is public and applies Apache-2.0 (LICENSE). User approved this draft on 26 December 2026. The public PR includes only original research text and code, literature citations, and sanitized technical evidence. This is not a journal submission, registration, or assertion of priority. No human peer review or external author contact has occurred.

Approved private v5 math source SHA-256: 1094d0801e34f74718932bdb352bde54e6b53266b26ae7a6a239f1695aa5b34f. Public editorial-only source SHA-256: 3a65677590f444ad99374014b7bbf1d730b0226425d20d6264491c9f9f8f3edf. Public PDF SHA-256: d357b91ebe32e85bbab3c6aed7c79210868baaf30e29d419b168df6d1b39714a (six A4 pages, two pdfLaTeX passes, no warnings or overfull/underfull boxes in final build).
