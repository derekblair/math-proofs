# Exact capacity at seven input bits and four survivors

Choose four distinct positions uniformly from a binary word of length seven, and report the four bits in chronological order. Let C_{7,4} be the Shannon capacity in bits per use of this finite channel. Let C_{≤4} be the capacity when the input words are restricted to at most four switches (five runs). We prove
```
C_{7,4} = log₂ Z,     Z = 2r₀+4r₁+4r₂+2r₃+2r₄+2r₅,
C_{7,4} − C_{≤4} ≥ log₂(50001/50000) > 0.
```
Every optimal prior puts positive mass on the orbit of the five-switch word 0010101, specifically between 5735 and 5736 parts per million. This is a capacity separation, stronger than the statement that short runs fail to generate the entire row hull. It is a finite fixed-survivor result, not a result about the continuum or the ordinary iid deletion capacity. The proof is written with a standalone exact-integer replay, not Lean.

## Exact algebraic radius and prior

Reversal and bit complementation act on input and output. The six output orbits in the least-representative order (0000,0001,0010,0011,0101,0110) have sizes s=(2,4,4,2,2,2). Select the six input orbits represented by
```
0000000  0000011  0000111  0010100  0010101  0011100.
```
For any word x let c_y be its integer count of four-position selections yielding y, so its row is c/35, and a_i the total count on output orbit i. The six selected rows of a_i form
```
A = [[35,0,0,0,0,0],
     [5,20,0,10,0,0],
     [1,16,0,18,0,0],
     [5,2,18,2,4,4],
     [1,7,9,5,10,3],
     [1,4,12,6,0,12]].
```
Define r_i=(2^B_i1 3^B_i2 5^B_i3 7^B_i4)^(1/1740)/35, with table
```
B = [[0,0,1740,1740],
     [3480,-4176,4785,-696],
     [770,3654,-615,-696],
     [1740,8352,-4350,522],
     [-3855,-783,1500,522],
     [3000,-2088,1050,522]].
```
The proposed output distribution assigns each word in orbit i the probability r_i/Z. For every input row,
```
D(c/35 || Q) − ln Z
   = [Σ_{c_y>0} c_y ln c_y − Σ_i a_i ln(35 r_i)]/35 .
```
All divergence calculations use natural logs in the proof. The replay verifies that the residual is zero on the six named orbits and strictly negative on all 30 remaining input orbits, by evaluating integer products: raise the ratio of the two products in this equation to power 1740 and clear negative exponents. No numerical logs or approximate optimization are used in the replay. There are 128 input words and 36 orbits, not a presumed restriction on eligible rows.

Let w be the vector of total prior weights on the six named input orbits. The unique solution of Aᵀw=35 (s_i r_i/Z)_i is w=35(Aᵀ)⁻¹(s_i r_i)_i/Z. The replay multiplies an exact integer scaled inverse by Aᵀ; checks enclosure of the r_i by rational intervals of denominator 10^12 using integer powers; and checks strict positivity of all entries of w with sign-correct linear interval endpoints. Summing the marginal equation yields Σw_i=1 since each row of A sums to 35. Put w_i uniformly within its input orbit. Its output mass is invariant under the output action, hence equals Q by these orbit equations.

For any prior π on this finite input alphabet, the chain-rule identity
```
I_π(X;Y)=Σ_x π(x) D(P_x||Q) − D(P_Y||Q)
```
bounds I_π by ln Z; the constructed prior attains it. Equality for any other optimal prior forces P_Y=Q and all its support inside the six active orbits. Its orbit weights then solve the same invertible system even if the prior itself is not invariant, since the aggregate row a_i is constant within each orbit. Therefore it must put the same positive weight on the five-switch orbit. The replay encloses that weight strictly between 5735/10^6 and 5736/10^6. It also verifies 4669892892430/10^12 ≤ Z ≤4669892892444/10^12; log₂ Z is approximately 2.223389461.

## Quantitative restricted gap

Use the following second output distribution, uniform inside each orbit, with orbit masses
```
(428292820,269029570,88363640,153104930,10861840,50347200)/10^9.
```
The replay checks every row from an orbit with at most four switches (32 orbits) has divergence to this distribution at most ln[(4669892892430/10^12)/(50001/50000)]. For a row c/35 with orbit sums a, the exponential of 35 times its divergence is the rational product
```
(∏_{c_y>0} c_y^c_y) · (10^9)^35 · ∏_i s_i^a_i
-----------------------------------------------------
                  35^35 · ∏_i Q_i^a_i ,
```
where Q_i are the six integer numerators of the second distribution's orbit masses. Thus the divergence bound is an integer cross-multiplication with the proposed bound raised to the 35th power. The same chain rule bounds the restricted capacity and proves the stated gap (about 0.00002885 bits or more).

## Replay and prior context

Run `node check.js` (Node 18+). Each row is constructed independently by literal four-index enumeration and an integer prefix subsequence DP before use in the certificates. This exhaustive finite check supplies the upper bound; the earlier six-moment linear support oracle alone cannot maximize convex KL divergence. There is no external dependency or use of approximate linear algebra in the checker. The known fixed-deletion model is studied by [Liron and Langberg](https://arxiv.org/abs/1309.1410); this exact information-capacity calculation makes no priority claim.
