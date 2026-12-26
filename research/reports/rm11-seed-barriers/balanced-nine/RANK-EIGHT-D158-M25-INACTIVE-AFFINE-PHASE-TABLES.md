# Affine coefficient tables for inactive-half phase orbits

For the inactive-half stage of the balanced-nine search, a quadratic
phase is encoded by its 22 coefficients. An orbit action composes the
phase's truth table with a given coordinate permutation, then xors
a given sign mask. The coefficient extractor is linear over the
two-element field. Therefore the action on coefficient words is
an affine map: compute its offset and its 22 columns once and
sum the indicated columns by xor.

Splitting the input word into blocks of 8, 7 and 7 bits lets the
checker apply each action with three small table reads. The same
splitting extracts the 15 quadratic coefficients; the independently
verified pure-quadratic Walsh table then identifies bent candidates
without a separate Walsh transform for each candidate. The moment
checks, orbit representatives, output order and lifted search are
unchanged.

On 17 recorded count-13 eight-active inputs, the optimized and
reference outputs matched byte for byte, including 3,667,222 emitted
phase records and every terminal count. In one alternating run the
phase step took 32.26 seconds with the reference and 13.32 seconds with
the tables, including process startup and I/O. This is a local
optimization, not an asymptotic or end-to-end performance claim.
The optimized kernel is in use on the remaining eight-active slots;
the result archives retain the reference replay.

[Reproduction archive, base64](m25-r7-inactive-affine-1432-part-00).
Gzip SHA-256:
`4f1e5cd226cc7c107cb30abcd611c61824922e7d3453d7714ed34ecd372db6fc`.
Decode, extract and run `bash replay.sh` using a C++20 compiler.
