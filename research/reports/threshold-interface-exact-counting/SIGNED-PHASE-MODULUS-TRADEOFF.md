# Trading growing modulus for signed interpolation cost

The [uniform phase reduction](UNIVERSAL-DYADIC-PHASE-CAPP.md) uses modulus q=O(√((m+1)B/ε)) if its extra query count and precision are polynomial in the input. There is a different deterministic tradeoff: one may use **any dyadic q≥4**, with multiplicative precision penalty exp(O((m+1)/q²)) and the query bound below. The remaining phase oracle still has to be implemented. This is not a constant-modulus solution with polynomial overhead.

Let α∈[0,h], h=2π/q, be the local angle between two adjacent roots, rotated so the first root is 1. Put
```text
u=sin(h−α)/sin h,   v=sin(α)/sin h,   S=u+v.
```
Then u+v exp(ih)=exp(iα), with 1≤S≤sec(h/2). To make the representation valid for both outcomes of a gate, we need real coefficients totaling one, not S. Use the four roots 1,exp(ih),−1,−exp(ih) with respective weights
```text
(S+1)u/(2S), (S+1)v/(2S), −(S−1)u/(2S), −(S−1)v/(2S).
```
The weights sum to one, their weighted phase is exp(iα), and their absolute mass is S. Rotate all four roots back to the original grid arc. Consequently a gate of Boolean output h_j may replace its arbitrary factor exp(iθ_j h_j) by the signed expectation of a q-root factor, exactly for both h_j=0 and h_j=1. Include the constant as h_0=1.

Take the product of these independent signed interpolation rules and factor out A=∏_j S_j. Given a point x, the normalized rule is an expectation of a unit-modulus product of the signs of the sampled weights times the selected grid characters. That product is a Fourier shape in the m+1 sampler coordinates. For each coordinate, approximate the four absolute sampling probabilities by dyadic quotas within O(ε/(B(m+1) A_0)) in total variation, where
```text
A ≤ A_0 = 2^ceil(16(m+1)/q²).
```
The bound follows from −log cos(π/q)≤(π/q)² for q≥4. All probabilities and A can be approximated to certified precision with polynomial bit cost in log(m B A_0/ε), since coefficients are elementary trig quantities and sin h is bounded below by a constant times 1/q. For q larger than the original dyadic order no rounding is needed.

Apply the [Gopalan–Kane–Meka Fourier-shape PRG](https://arxiv.org/abs/1506.04350) to the dyadic sampling alphabet with accuracy O(ε/(B A_0)). This approximates the product expectation uniformly for every Boolean gate pattern, with no probabilistic input assumptions. Each output seed requires one low-order complex phase query (two cosines) on the same bottom gates and input bits; its signed coefficient is known. Oracle error O(ε/(B A_0)) suffices because the total variation is at most A_0, and the original Fourier synthesis has absolute coefficient mass O(B). Up to the original quasi-polynomial frequency list, the seed log-count is
```text
O(L (log(L+2))²),     L = log((m+1)B/ε) + (m+1)/q² .
```
Thus a polynomially accurate oracle at the unsigned square-root scale can instead be traded for a smaller q and subexponentially small accuracy, when (m+1)/q² is suitably sublinear in n. For fixed q and arbitrary polynomial width this can be far too expensive and does not remove the open growing-modulus backend.

There is a matching local absolute-mass constraint for this method. At an arc midpoint, the magnitude of the radial projection of **every** q-root is at most cos(π/q) because q is even. Any real signed mixture that synthesizes the unit midpoint exactly has coefficient absolute mass ≥sec(π/q), by radial projection and the triangle inequality. The rule above attains that bound. This is a lower bound only on exact single-factor real-signed synthesis, not on correlated rounding or arbitrary oracle reductions.

`replay-signed-phase-interpolation.cjs` verifies midpoint interpolation in Q(√2,i) against the literal tensor product on all 62 Boolean patterns up to five factors, using 37,448 exact integer terms after clearing powers of four; it also checks 1,542 numerical arc points for consistency. The general analytic rule is proved above; the PRG is not executed in the replay. No Lean or priority claim.
