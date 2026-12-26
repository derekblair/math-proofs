# Rank-six weight 128 cannot have deviation four

The last [deviation-four case](RANK-SIX-WEIGHT128-DEVIATION4.md)
reduces to four deletions, m=24 and an affine four-flat G
of changed active directions. It is excluded below.
This does not exclude the higher deviations or any entire
residue case. The argument is an integer calculation.

Outside G the mean is -8. In each such sector the number
of non-origin projected magnitudes equal to two is exactly
the low count; all other non-origin magnitudes are six.
For each of the three non-origin spatial v rows write r for
the number of outside-G ternary Walsh positions. Those
positions must span the two-dimensional quotient modulo
the direction space of G, else the integer spectrum lies
in a proper affine span with too few outside positions.
Thus r>=2. There are at least sixteen lows on G, so
the three r values sum to at most eight.

## A row with two outside positions has weight 42

Modulate G to a linear space and normalize the two
independent outside terms to pure quotient characters.
On each of sixteen internal positions x the local table is
center(A(x)+s1+s2) on four quotient positions, with A
ternary and s1,s2 signed coordinate characters. If A=0,
the table has weight two and coefficient -2 at either
signed singleton character. If A=±1, it has weight three
and coefficient +1 there. Thus the magnitude at either
original outside frequency is |16-3 N0|, with N0 the
number of internal A zeros. It must be two, giving N0=6
and total row weight 42.

Here d=158 and v at the distinguished row has support 60,
so the other supports sum to 98. Two rows of weight 42
would leave weight at most 14 in the third. But in that
third row there are at least 44 magnitudes six outside G,
whose energy alone exceeds 64*14. Thus the only outside
count allocation is (2,3,3).

All eight allowed outside lows are used. Each sector in G
has one low, of mean -12 on four directions or mean -4 on
twelve. Its projected magnitudes are (2,2,2) or (2,2,10).
In the row with two outside positions, let c be the
number of magnitude-ten positions on G. Its energy is
64*27+96c, so weight 42 forces c=10. For each of the two
remaining rows with three outside positions, its weight
is (53+3c)/2 and is even, hence c=1 modulo four.
The two c values sum to two, so both are one and both rows
must have weight 28.

## A row with three outside positions cannot have weight 28

If the three quotient directions are distinct, normalize
the first two to pure coordinate characters; the third
is their product with a sign c(x) that may vary across
the sixteen internal positions. The local inverse is
center(A+s1+s2+c s1 s2). Its four terms give the following
possibilities:
- A=-c: weight four, with coefficient -2 at the first
  signed singleton position.
- A=0: weight three, with coefficient +1 there.
- A=c: weight one, with coefficient +1 there.

Thus the exact outside coefficient has magnitude
|16-3 N|, where N counts A=-c. It must be two, so N=6.
The minimum possible weight is then 4*6+1*10=34.

If two quotient directions coincide, their actual
frequencies are distinct, so their internal signs agree
on eight positions and cancel on the other eight.
On the agreeing half the two terms sum to minus the
first sign modulo three and are joined by the remaining
independent outside term. The same two-term calculation
gives a coefficient of magnitude |8-3 N0| at either of
the repeated-direction frequencies. It must be two, so
N0=2. Its weight on that half is 3*8-2=22. On the
cancelling half there is just one outside character; the
local table has weight at least two at each of eight
internal positions. The total is at least 38.

Both cases contradict weight 28. Together with the
[deviation-two result](RANK-SIX-WEIGHT128-HYPERPLANE.md),
the weight-128 residue now requires t>=6.
