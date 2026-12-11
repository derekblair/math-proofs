# Kernel check of the phase bit planes

Min11PhasePlanes.merge_word proves that the XOR and carry rules used
for the low and high Boolean planes implement addition modulo four.
Min11PhasePlanes.planes_word lifts the identity to arbitrary lists of
disagreement bits. The axis and pair coefficient recovery identities
are also checked on symbolic Boolean coefficients.

Lean 4.34.1 with --trust=0 -DwarningAsError=true passed. The list
theorem printed only propext and Quot.sound. This checks the
pointwise arithmetic behind the phase shortcut, not the bit-packed
C++ implementation, rank table, graph of implications in the
enumerator, or the chart exclusions.
