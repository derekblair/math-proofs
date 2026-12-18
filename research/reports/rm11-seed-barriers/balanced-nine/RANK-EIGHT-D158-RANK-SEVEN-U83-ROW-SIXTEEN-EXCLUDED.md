# The u83 short orbit at catalogue row 16 is excluded

The zero-based row 16 signed short support is
`00000000000000010000008108010117` with a single negative sign at
27. It cannot occur in the 31-point, minimum-ten, rank-seven
branch of the balanced nine-variable nonlinearity-242 problem.
This does not exclude the other signed orbits of weight 83.

The basis (8,17,1,2,4,32,64) gives four distinct normalized
ternary spectral-zero targets, of sizes (11,11,11,12), and six
compatible linear quotient actions. The
[general signed projection reduction](RANK-EIGHT-D158-RANK-SEVEN-U89-U86-ORBIT-EXCLUSIONS.md)
applies with the corresponding phase twist.

All 9,801 cost profiles have exact terminal records. In 17,886
phase trials, 81 compatible projected phases occurred in 28
scopes. Complete lifting under the compatible group and physical
placements rejected every one by the full Walsh cut. Nine joins
used the memory-bounded late-lift solver; other profiles used
the general solver, with full-action replay of every nonzero
projected match.

Run `bash replay-rank7-generic-16.sh verify` to reconstruct the
inputs, check ledger coverage and rerun all late joins and all
positive projection scopes. `full` also reruns every other
profile. This is exact external computation, not an end-to-end
Lean proof, and the original conjecture remains open.
