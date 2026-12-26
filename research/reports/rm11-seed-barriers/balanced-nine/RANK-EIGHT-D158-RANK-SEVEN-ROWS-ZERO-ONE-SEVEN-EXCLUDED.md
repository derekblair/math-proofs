# Three more signed short orbits are excluded

The following zero-based catalogue entries cannot occur in the
31-point, minimum-ten, rank-seven branch of the balanced
nine-variable nonlinearity-242 problem:

| Row | Walsh support size | Unsigned support mask | Negative sites |
| --- | ---: | --- | --- |
| 0 | 83 | `0000000000000001000000010001013f` | none |
| 1 | 86 | `0000000000000001000000010001013f` | 3 |
| 7 | 80 | `00000000000000010000000100034117` | 14, 17 |

This brings the branch to **15 of 27** signed short orbits
excluded. It does not settle the other orbits or the conjecture.

## Recorded exact cases

| Row | Cost profiles | Generic final-phase trials | Profiles reaching a projected match |
| --- | ---: | ---: | ---: |
| 0 | 2,148 | 21,880 | 8 |
| 1 | 2,969 | 19,035 | 0 |
| 7 | 1,233 | 66,350 | 2 |

The [general four-channel reduction](RANK-EIGHT-D158-RANK-SEVEN-U89-U86-ORBIT-EXCLUSIONS.md)
explains the normalized target construction and cost profiles.
The replay regenerates the signed-zero targets, compatible
symmetries and all profile keys from the catalogue, then checks
the recorded scope and trial counts. Row 0 uses three
anchor-only dictionary cases, and row 7 one; these generate
later dictionaries on the masks requested by the unsigned
quotient test, rather than storing a large unconditional dictionary.

The other special row 7 profile, q=19 with all inverse sizes 18
and costs three, has two double fibres in disjoint channel pairs.
The two pairs use two spatial masks differing by a single swap.
A flat sorted dictionary contains 3,840,768 phase records across
3,643,328 support masks. The quotient symmetries leave 3,030
canonical anchors. The 169,435 possible swaps passing the unsigned
test include 3,643 whose second mask is also in the dictionary.
Their pairwise phase comparisons give no compatible signing.

## Full physical checks via orbit lifting

A projected symmetry need not preserve all the physical
unsigned inequalities. For each of the ten profiles with a
compatible projected sign, the verifier now lifts every retained
linear action, rather than re-enumerating the entire projected search
with that symmetry turned off.

For a compatible linear frequency action M, find one tuple of
per-channel translations b_j taking each normalized target to itself.
The tuple satisfies `sum b_j = omega + M(omega)` over F2^5,
where omega is the XOR of the target-normalizing shifts. On spatial
channels the action sends a site x to M-transpose times x and
multiplies its sign in channel j by the b_j character at x.
The translation identity preserves the normalized singleton product.
Every projected candidate can be moved to an enumerated
representative by such an action and a translation; choosing one
valid tuple per action is enough because every compatible phase
at that representative was enumerated. Applying the inverse
linear actions with compatible tuples recovers the possibilities.
Plain translation of an entire opposite support preserves
all its unsigned Walsh magnitudes and can remain reduced.

For every lifted phase, the code restores the actual channel shifts
and tests each permitted channel placement and the complete unsigned
Walsh inequalities. No lift in any of the ten profiles survives.
The optional physical witness files from earlier rows 3 and 23
are also included: a pinned Lean 4.34.1 run kernel-checks the
explicit real-frequency rejection of twenty listed supports.
It does not establish that the external enumeration of those
supports was complete.

Run `bash replay-rank7-generic-0-1-7.sh verify` to regenerate the
case keys, rerun the five special support joins and ten
full-space checks, and verify all recorded counts. Full mode
also recomputes every generic phase search. These are exact
computations with written reductions, not an end-to-end Lean
proof of the orbits or the original conjecture.
