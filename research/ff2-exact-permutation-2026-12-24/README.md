# [PROVED*] Exact 2D Fasano–Franceschini permutation tail — draft review

This is a public draft research packet approved by project lead Derek Blair; **not merged, journal-submitted or human peer-reviewed.** AI-assisted proof development and independent AI verification are disclosed in the manuscript.

- [Typeset LaTeX paper (PDF)](paper.pdf)
- [LaTeX source](paper.tex) (compile twice with pdfLaTeX; no external bibliography tooling needed)
- [Accessible Markdown manuscript](manuscript.md)
- [Exact frozen Lean certificate](gp2-ff-exact-ee5d466f.lean)
- [Dated novelty and statement-fidelity audit](novelty-audit.md)
- [Replay command and audit](verify.sh)

## Scope

For equal-size samples and distinct integer coordinate ranks on both axes, the strict-open-orthant group-averaged FF exact inclusive permutation p-value has a one-query exact rational decoder from a hard particular planar #CSP(F) problem. The integer tail is #P-complete under polynomial-time Turing reductions. The finite certificate's exported theorem is GP2Pop.rawDrawing_gpFF, conditional on explicitly certified finite planar layout data. Published external graph drawing and counting dichotomy theorems supply polynomial-time source preprocessing and hardness; they are cited, not re-proved in Lean. The classical 1D FP boundary is not a novelty claim. Do not infer Peacock's variant or constant-error approximation hardness.

## Verification

Frozen proof exactly 550,581 UTF-8 bytes; SHA-256 ee5d466fec56d51a58710ba9ce6385d77f77df360b3ac6191322c17f345dae6d. Lean 4.34.1 with Std only (no Mathlib imports, no installs/cache needed). Run bash verify.sh from any directory. Two author strict passes, plus independent exact separate-machine strict replay on Nibbles (Lean 4.34.1 5045d005; Lean subprocess exit0, 243.37 seconds). 385 raw axiom reports; 380 standard-only, 5 axiom-free, no nonstandard, warnings or errors; independent statement and whole readable proof reviewed. Independent postprocessor initially miscounted only axiom-free lines; raw reports reparsed correctly, no source modification. No sorry/admit/native_decide/custom axioms. This standalone source is a research packet, not registered as a default lake-build module. A full repo build was not run.

License: repository Apache-2.0, per explicit project lead draft-release approval. Exact model identifier not exposed by the runtime; no fabricated identifiers. Human peer review and publication consent for formal submission remain separate. This PR does not include the newer dense precision approximation supplement, which awaits separate independent replay.
