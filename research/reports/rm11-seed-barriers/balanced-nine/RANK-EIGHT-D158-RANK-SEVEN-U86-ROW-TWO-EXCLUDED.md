# The u86 short orbit at catalogue row 2 is excluded

This result applies to zero-based catalogue row 2, whose unsigned
spatial support mask is `00000000000000010000000100010357` and
whose short signs are all positive. It is a different u86 orbit
from the previously excluded rows 10 and 23. It raises the count
to eleven of 27 excluded short orbits in the 31-point,
minimum-ten, rank-seven branch of the balanced nine-variable
nonlinearity-242 problem. It is not a solution of the conjecture.

Using spatial basis (1,8,2,4,16,32,64), the four normalized
frequency targets have sizes (9,11,11,11) with two target classes
and 36 compatible linear actions in the projected problem.
The [general four-channel reduction](RANK-EIGHT-D158-RANK-SEVEN-U89-U86-ORBIT-EXCLUSIONS.md)
explains the coordinates, the local singleton parity and the
symmetry preservation. The exact case generator enumerates 2,008
cost profiles; the generic solver covers 2,007, making 10,224
final-phase trials with no compatible signing.

The last profile has q=21, four inverse weights of 21 and
costs (0,4,4,4). The projection has only singleton fibres, so all
four spatial masks coincide. There are 192 clean principal masks;
96 pass the unsigned quotient test. Generate the cost-four
peripheral phases only on those masks. Matching one phase plus
the principal phase against pairs of peripheral phases produces
384 exact checks and zero matches.

Run `bash replay-rank7-generic-2.sh verify` to validate the complete
record and rerun the specialized join. The result is written
reductions plus exact external computation, not an end-to-end
Lean proof.
