# Two horizontal rooted arms can suffice at a common mark center

A marked cubic tree quotient has each original leaf assigned one
mark, and leaves of the same mark are identified. Fork colorings
use the three nonzero values in F2², with zero sum at internal
trivalent vertices. A rooted arm's profile records the possible
vector of total loads on the marks, with its stem color fixed.
Use A,B,C=A+B for the three nonzero colors.

A complete H row on an arm's OWN support T supplies a base load
s·b (stem s, b an odd binary vector on T) plus either direction
u·E_T for either u≠s. Here E_T is the space of even binary
vectors on T. The base is the same for either choice: the H row
and its tau-diagonal share their normalized p=0 point. This
uses completeness of the H row, not just an affine-hull claim.

Suppose a trivalent center has arms 1,2,3 with stems A,B,C, and
every label occurs in at least two arms. All results below use
no connectivity assumption (they are arithmetic sufficient
conditions local to the center).

## Two H arms missing two different labels in total

Suppose arm 1 is missing only y, arm 2 missing only x, and x≠y.
Assume each supplies a full own-support H row. Arm 3 necessarily
contains both x,y and may otherwise be arbitrary. Let a be the
bit b_1(x) in the first H base, and b be b_2(y) in the second.
The load of the third arm is A·p+C·v, with p even and v odd.

Choose H variation directions (u,w) for arms 1,2 from
(B,A), (B,C), (C,A). At x only arm 1 varies, so the third
load there plus A·a must belong to {0,u}; at y only arm 2
varies, so the third load there plus B·b must belong to {0,w}.
These conditions explicitly become, for the three choices:

1. p_x XOR v_x = a and v_y = b;
2. p_x XOR v_x = a and p_y = b;
3. p_x = a and v_y = b.

At every other label both independent directions are allowed,
so a unique correction is available. The corrections automatically
have even parity in both directions: the sum of all uncorrected
loads is A+B+C=0, and the two directions are independent.
Consequently any successful selected pair of allowed directions
gives a nowhere-zero coloring of the entire quotient.

Merge all other leaf labels of the third arm into z, without
imposing any balance condition on z. Loads on x,y do not change.
For a three-label normalized profile use packed value 4p+v,
where p and v are two-bit restrictions to x,y; their z bits
are forced by total stem C. The 83-state support-tagged exact
closure contains 72 states with x,y both present. In every
one and for all four anchor pairs (a,b), at least one of the
three tests succeeds. Thus the result is unconditional for
these two rich arms; the third need not be rich.

## One full H arm and another H arm missing one label

If arm 1 has H on all labels and arm 2 has H missing only y,
choose variation directions B,A for arms 1,2. There is only
one deficit bit at y, the A coefficient (the functional
annihilating B). The third arm contains y. If it has at
least one other label z, its affine span contains the pure
stem variation C·(e_y+e_z), so the bit takes both values in
actual data. (A Boolean functional is constant on a set if
and only if it is constant on its affine span.) One therefore
cancels the deficit. If the third arm has only y, its load there
is C: choose first variation B if the full H anchor bit is 1,
or C if it is 0. The other H direction may be A in either case.
The span fact can also be checked by
merging all third-arm labels other than y into z and checking
the same small, exact closure.

## One full H arm and another H arm missing two labels

If arm 1 has H on all labels and arm 2 H missing two distinct
labels x,y, arm 3 contains both. Use variation directions
(B,A) or (C,A). Let a be the two H base coefficient bits of
arm 1 at x,y. The two deficit conditions reduce respectively
to (p XOR v)|{x,y}=a or p|{x,y}=a in the third-arm profile.
The same exact closure covers all four possible a except
for three profile/support pairs:

- values {13,14}, support {x,y};
- values {6,7,9,11}, support {x,y,z};
- values {6,7,9,11,13,14}, support {x,y,z}.

Each exception misses only a=00. Thus this method is conclusive
if there is a complete H row with a nonzero anchor bit at one
of the two missing marks, or if the third-arm projection is
not in the three-state list. It does not settle the residual
cases, and does not give a full six-mark theorem.

## Replay

`profiles.py` iterates the exact support-tagged closure;
`audit_physical.py` independently joins literal F2² load vectors
with all palette permutations, and checks those local tests in
physical colors. Ordinary Lean checks the local tests on the full literal table in
`Profiles.lean`. The closure itself is checked by both program enumerators.
The graph gluing proofs are written above.
