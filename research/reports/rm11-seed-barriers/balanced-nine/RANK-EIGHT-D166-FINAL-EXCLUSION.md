# Both remaining rank-eight profiles require half-distance at most 164

This rules out half-distance 166 in the two remaining
rank-eight profiles of
[Lou–Xu–Wang's balanced nine-variable nonlinearity 242 problem](https://arxiv.org/html/2610.17897v2#S4).
Together with the previous exclusions at 168 and above
and the evenness of the half-distance, it improves the
upper bound in both profiles from 166 to 164. It is not an
exclusion of the full profiles or a Lean-verified result.

At d=166 the ternary support count m and the flip count w
obey m+w=31 and m is odd and at least 15. Prior work has
excluded w=0,2,4,6,8,10,12. Here we exclude 14 and 16.

## A short spectral side

For w=14 and w=16 the ternary support sizes are 17 and 15.
Both have full affine rank eight. Use the affine evaluation
code and count the smaller of the two support intersections
for each of the 255 nonzero linear forms. The exact moment
replay shows:

- For 17 sites, if every smaller side has size at least
  six except possibly one, the only surviving enumerator
  has a single side of size one. That side is impossible:
  its integer Walsh half-row A has a coefficient of
  magnitude 128 (the inverse is a signed character), whereas
  the half-row equation bounds |A| by 18+3w=60.
- For 15 sites, smaller sides of size at least five, except
  possibly one, are impossible even at the weight-enumerator
  level.

Thus for w=14 there is a side of size at most five and
for w=16 a side of size at most four, even if we leave
one pairing direction unrestricted.

On such a side write the usual 2A−6T=σb with
b in {12,−4,−20,−36}. The spectral hull has dimension at most
four (at most three for w=16). An odd number of correction
terms forbids zeros of A; at most four terms force full
rank. For six, eight and ten terms the previously
verified small-side obstructions apply, including to
paired sites. For twelve terms the argument used at
d=166 also applies at this smaller size: with nonzero
correction XOR the proper hull would have dimension
six, and with zero XOR the phase difference is supported
in a hull of codimension at least three, hence zero.
The q=q0 necessary Walsh-sign test of the twelve-term
replay then fails. That test does not require unpaired
sites: when the seven-dimensional Walsh row is nonzero
at an occupied site, both outer spatial lifts have the
same bent-dual sign.

It remains to exclude k=14 and k=16 correction terms
on short sides. A nonzero correction XOR again forces
a proper half-hull of dimension six, so only zero XOR
needs consideration. This reasoning works even without
discarding any direction. In particular, the one-exception
code bounds above are more than sufficient.

## An exact moment for the Walsh support signs

Let n(y) count the negative signed-character terms of T,
so T=k−2n and n has constant parity because the correction
XOR is zero. At a zero of A, |T| is 2 or 6, forcing
n even for k=14 and odd for k=16. Put
q0(y)=bit1(n(y)), the second bit of this count.
It is quadratic, and the palette shows that the phase q
of σ equals q0 wherever A=0. The difference is supported
in a hull of codimension at least three, impossible for
a nonzero Boolean polynomial of degree at most two.
So q=q0 identically.

For |T|=2,6,10,14 respectively, the signed values σT are
−2,6,−10,14. Let a_j count the |T|=j sites. Since there are
128 frequencies and k distinct signed correction sites,
Parseval gives
```
a6 + 3 a10 + 6 a14 = 4 k − 16.
```
Let W be the seven-dimensional Walsh row of σ. Its support
is an affine hyperplane, with nonzero entries ±16, because
q has polar rank six. At each occupied correction site in
this support, the correction sign must equal W(x)/16,
whether the site is paired or not. Let B_count be the
number of correction sites there. Pairing T with σ gives
```
16 B_count = −2 a2 + 6 a6 − 10 a10 + 14 a14
           = 32 k − 384 − 32(a10 + a14).
```
In particular B_count is even and is at most 4 for k=14
and at most 8 for k=16.

To see B_count is at least four, write L for the affine
span of the correction sites. Along any annihilator of
its direction space T changes by a common sign, and the
above q0 sign as a function of T is odd in T. So W is
supported in L. This gives dimension(L) at least six;
if equal to six, all k correction sites are in the
support of W, contrary to the bound. If dimension(L)=7,
not all correction sites can lie in the complementary
affine hyperplane, so B_count is positive. With zero
correction XOR the polar matrix of q0 is sum_x x xᵀ:
in bit1(n)=sum_{i<j} n_i n_j the cross terms simplify
by (sum x)(sum x)ᵀ=0. For a radical vector z the
XOR of the sites with z·x=1 is therefore zero, and the
complement's XOR is also zero. The Walsh support
selects one of these halves. It cannot contain exactly
two distinct correction sites, which have nonzero XOR.
This proves B_count≥4. For k=14 we get a10+a14=0;
for k=16 we get a10+a14≤2.

## Final peak contradictions

With q=q0, the palette gives |A|≤24 at the ordinary
|T|=2 or 6 sites, and |A|≤48 even at the |T|=10 or 14
sites. On a spectral hull of rank r, A is the Walsh
row of an r-dimensional centered ternary row multiplied
by 2^(7−r), up to the usual affine normalization.

For k=14 there are no extreme sites, so |A|≤24. A hull
of rank at most two cannot have any nonzero coefficient.
For rank three the normalized eight-entry Walsh row would
have integer values of magnitude at most one. Parseval
forces its spatial row to have at most one nonzero,
making the ternary spectrum empty or full, not a
nonempty set of at most five points. For rank four the
five-point side is a signed affine basis, with normalized
peak 9 and lifted peak 72, impossible.

For k=16 the rank is at most three. Ranks zero and one
are impossible by divisibility and |A|≤48. At rank two
a nonzero normalized coefficient can only have magnitude
one and must occur at an extreme site (there are at most
two). Its squared sum is then below four, contradicting
Parseval for a nonzero centered row of length four.
At rank three the four-point side is a signed affine
basis; its normalized magnitude-three peak occurs at
four frequencies. After lifting, each needs |A|=48, but
there are at most two extreme sites. This final
contradiction excludes k=16 and completes the distance.

```sh
python3 rank-eight-d166-final-flip-moments.py
```
