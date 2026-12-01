# Odd soluble groups with a prime Fitting quotient

This package includes the exact Fitting extension-count infrastructure and a strict comparison with explicit groups of order 2^m. For fixed odd n ≤ 2^m and m ≥ 48, any finite soluble pairwise nonisomorphic family of groups of order n with prime Fitting quotient index has strictly fewer members than the constructed dyadic family. The prime index may vary and need not be coprime to the kernel order. A fixed kernel order and fixed prime quotient order already suffice at m ≥ 47 given the stated bound on the kernel. Composite Fitting quotient orders are not compared.

Use Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. Set LEAN_PATH to include this extracted directory and the pinned package olean directories. In the extracted directory run:

    sha256sum -c SOURCE.sha256
    ./replay.sh

No checkout beyond the pinned Mathlib environment is needed; all non-Mathlib sources are here. The log shows a fresh exact dependency compile and two independent imports; only propext, Classical.choice, Quot.sound occur.
