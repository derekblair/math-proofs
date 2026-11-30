# Centered angular comparison in Lean

`BinomialAngularKL.centered_sharp_comparison` handles the literal finite
binomial tilted sum for all integers n ≥ 2, 0 < p < 1, and x < 1.
Write a = 1−x, τ = an and θ(q) = arcsin √q. The bound is

    tiltedSum ≤ p^τ + (1−p)^τ + angularMeshError(n) + sharpCoefficient(τ,p)/√a.

Here `sharpCoefficient` is the integral of the actual angular KL kernel
times √(2τ/π). Neither its Poisson envelope nor any numerical guard is assumed
in the theorem. The two endpoint terms are exact.

The cells are the half-open intervals with endpoints θ((k−1/2)/n)
and θ((k+1/2)/n). Their interiors do not overlap. Convexity of the angular
density gives the lower bound needed to absorb the binomial self-mode
Stirling prefactor. The maximum half-width is the reflected extreme
θ(1/n)−θ(1/(2n)); its integral normalization gives precisely the mesh
error used by the written proof.

The replay stitches the unchanged content of the #211 angular base at
`587d1893678d3fc242d76033901264e5f47bbca5`, removing its local imports and
qualifying three whole-line integral rewrites to avoid namespace ambiguity
in the stitched file. Its input SHA-256 is
`c612799b49f7fe7970645e07b04d02b020117a51a5d14799e3f18ae6bcf8f30c`.
Pinned Lean 4.34.1 with Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612` exited zero. The comparison uses
only `propext`, `Classical.choice` and `Quot.sound`.

Replay with a local repository containing the pinned #211 commit, and a
Lean executable with Mathlib already on its search path:

    bash VerifyCenteredSharp.sh /absolute/path/to/math-proofs lean -j1 --stdin

This verifies the finite-to-integral reduction, not the full conjecture.
The sharp coefficient comparison to two Poisson kernels, the adaptive
rectangle guard, and the remaining sparse middle certificates are not
part of this Lean theorem.
