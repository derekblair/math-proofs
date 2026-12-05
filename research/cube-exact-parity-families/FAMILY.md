# Additional exact fully frustrated and two-colour dimensions

Let a fully frustrated signing of the n-cube mean that each square has sign product -1. Write F_n for its minimum possible number of negative edges (over every such signing), and B_n for the maximum possible size of one colour class in any two-colouring of cube edges in which **both** colour classes are square-free. B_n is not the unrestricted Turán number.

## Exact family

Write r = d·2^k with d a positive odd integer and k ≥ 3, and choose an integer a with

    1 ≤ a ≤ 3·2^(k−3).

For either sign ε ∈ {−1,+1}, put n = r² + 1 + ε·2da and μ = r + ε·da/r. Then

    F_n = (n−μ)·2^(n−2),        B_n = (n+μ)·2^(n−2).

In particular F_63=441·2^58, B_63=567·2^58, F_67=471·2^62 and B_67=601·2^62. The same construction gives the exact maximum μ of the normalized signed-degree mean in the fully frustrated class. In the unrestricted problem it gives only ex(Q_n,C4) ≥ B_n.

### Construction and proof

Use the canonical signed coordinate operators Γ_i on a Boolean cube: (Γ_i f)(x)=(-1)^(sum of bits of x below i) f(x xor 2^i). They are symmetric, square to I, and distinct coordinate operators anticommute. For positive integral weights w write Γ_w=Σ_i w_i Γ_i; its square is (Σ_i w_i²)I. For a unit-valued spin f, its weighted local field is h(x)=f(x)(Γ_w f)(x).

We use [Wang, arXiv:2611.14906v1](https://arxiv.org/html/2611.14906v1), Lemma 2.1 (four-way and pair refinements), Theorem 2.2 (primitive integral weight vectors lift to unweighted cubes), and Lemma 4.1 (weight synthesis). These are used as published mathematical results, not assumed to have been formalized in the accompanying Lean checks.

1. Let R=2^k and q=R/2. A one-edge weighted cube with weight R and the all-positive spin has constant local field R. Split the weight into four copies of q with the four-way refinement. Repeatedly split **one** of these copies to q² unit weights. This leaves three weights q, q² units, and still a Boolean eigenfunction of eigenvalue R.
2. Use the published weight-synthesis Lemma 4.1 on two weights q and q of the units. For a≤q/2 it gives a weight a. For q/2<a≤3q/4 first synthesize b=2a−q; this is positive, even, and at most q/2. Pair-refine the distinct even weights b and the third, untouched q to obtain two copies of (q+b)/2=a and two copies of (q−b)/2>0. In both cases at least q²−q other unit coordinates remain, regardless of internal choices in the selected block. All refinements preserve the weighted Boolean local field R.
3. Now multiply **all** weights by d. The fixed Boolean f is an eigenfunction with constant field r and squared-weight norm r². A coordinate has weight da; besides it there are unused coordinates of weight d. Replace the chosen weight da by da+ε. Unless ε=−1 and da=1, all weights remain positive. The new vector has gcd one since it contains d and da+ε. Its squared-weight norm is n=r²+1+2εda. The same spin f has local field r+ε f(x)(Γ_j f)(x), hence every field is r−1 or r+1. Theorem 2.2 lifts it to a Boolean spin on the unweighted n-cube and preserves this field distribution.
4. In the exceptional decrement case da=1 (hence d=a=1), delete the selected unit coordinate and restrict f to a fixed value of this coordinate after moving it to the front by a signed coordinate permutation. Use the zero slice, which leaves the signed separator conventions on all other coordinates unchanged. Subtracting its original directional contribution from r leaves only fields r±1. The remaining positive weights include other units, so the same lifting theorem applies, now in dimension r²−1. This is the claimed minus formula.
5. In any of the resulting unweighted signings, A²=nI gives the squared mean of local fields equal to n. Since each field is r±1, h²=2rh−r²+1 pointwise, and its mean is exactly (n+r²−1)/(2r)=μ. For an arbitrary fully frustrated signing, every square parity matches the canonical signing, so their edgewise ratio is a vertex switch (squares generate the cube cycle space). Its local fields are odd, whereas r is even, so (h−r)²≥1. The same squared mean n then bounds its signed mean above by μ. Counting each signed edge twice gives the equality for F_n.

For the B_n upper bound, the same proof covers colourings with even nonmonochromatic squares. Sign an arbitrary pair of complementary square-free colour classes using one colour class T as negative. Let a_alt count squares with two negative opposite edges. Since T meets every square, and T itself contains no square, the adjacent-edge cross terms in the squared signed degree sum give

    Σ_x h(x)² = n·2^n − 8a_alt,     Σ_x h(x) = n·2^n−4|T|.

Indeed a square contributes 2(ab+bc+cd+da)=2(a+c)(b+d) to the cross terms, where a,b,c,d are its signs cyclically; with neither monochromatic pattern present, it is −8 for alternating signs and zero otherwise. Summing (h−r)²≥1 now gives |T|≥(n−μ)2^(n−2)+a_alt/r. Apply to either colour. Fully frustrated signings attain this bound with a_alt=0, giving B_n exactly (Wang Proposition 6.1). This does not upper-bound an unrestricted square-free graph, because its complement may contain squares.

## Controlled construction for dimensions 63 and 67

replay_63_67.py does not use the general synthesized-weight lemma for these examples. It builds the 16-entry eigenfunction of the four-cube in a few integer operations and tests the complete four-way intertwining identity on the local basis. Starting from weight 8, it splits the first coordinate three times, reaching the 10-coordinate weighted cube [1,1,1,1,2,2,2,4,4,4]. Its 1,024 vertices all have field 8, independently checked. Changing the initial 1 to 2 creates n=67; deleting it in the zero slice gives n=63. The base field histograms are respectively {7:448,9:576} and {7:288,9:224}. The script then constructs an explicit symbolic signing of each full cube using only signed swaps and four-way lifts, and evaluates actual edges and local fields at fixed diagnostic vertices. These spot checks are not the proof of the larger-cube result: the exact per-vertex field distribution follows by the intertwining identity and the parity map, which has eight preimages per source bit. Ordinary vertex switching of the canonical full signing makes all square products negative.

The frozen control JSON contains the exact lift instructions and weighted base sign masks. The Lean module checks the small weighted profiles by kernel reduction. It does not formalize the lift composition, the general Wang results, or the unrestricted problem.

## Relation to existing results

The [arXiv version history](https://arxiv.org/abs/2611.14906) showed only v1 (11 Nov 2026) when checked. Its Theorem 1.1 lists r²+1 and, when 4 divides r, the six offsets p·r/2 for p∈{±1,±2,±3}; these are offsets of even multiples of da only in certain parameter cases. For r=8 the listed exact side dimensions are 53,57,61,65,69,73,77, not 63 or 67. Our family has a genuinely new subfamily relative to that statement (e.g., d=a=1 gives dimensions r²−1 and r²+3 for every power of two r≥8). The classical [Bialostocki result](https://combinatorialpress.com/ars/vol16a/) is a spectral larger-colour upper bound, and classic Brass–Harborth–Nienborg equality at powers of four is the constant-field starting point, not equality at our off-square dimensions. Direct searches for explicit 63/67 and the r²−1 and r²+3 formulas did not find an earlier statement; no priority beyond this audit is claimed.

## Additional heavy-coordinate Hamming family

The following separate construction generalizes the Hamming block in Wang Lemma 3.2. Keep R=2^k, r=dR, and set m=2R−1. The perfect binary Hamming code of length m has parity-check columns the nonzero binary vectors of length k+1. Every word outside the code has a unique neighbor in it (flip its nonzero syndrome column); codewords have no adjacent codeword.

Let η be the indicator of this code and g=A_mη in the canonical signed m-cube. Then g is zero on the code and ±1 everywhere else. Also A_mg=mη from A_m²=mI. Place a heavy coordinate first, with weight R−1, and weight each of the remaining m coordinates by 1. In the two layers of the heavy coordinate the weighted signed operator is

    [[ A_m,       (R−1)I ],
     [ (R−1)I,    −A_m   ]].

The functions g+η and g−η are Boolean because the supports of η and g are disjoint complementary sets. Applying the displayed block to (g+η,g−η) gives R times that vector, using (R−1)+1=R and m−(R−1)=R. The squared-weight norm is (R−1)²+m=R².

Now scale by d and perturb the heavy weight d(R−1) by ε=±1. Both resulting weights remain positive for k≥3; the gcd is one because all the other weights are d. The local fields become r±1 and the same argument gives exact F_n and B_n at

    n = r²+1+ε·2d(R−1) = (r+ε)²−ε·2d,
    μ = r+ε·d(R−1)/r.

The explicit weighted base check replay_hamming_51_79.py enumerates the complete 2^16 vertices for R=8,d=1, using its own F2 syndrome construction and verifying both signed field profiles. It gives μ_51=57/8 and μ_79=71/8, B_51=465·2^46, F_51=351·2^46, B_79=703·2^74, F_79=561·2^74. These two dimensions also lie outside Wang v1's stated exact-dimension list. The final unweighted cubes follow by the published lift and are not enumerated.
