# Exact threshold SAT on almost-monotone depth-two circuits

The arithmetic below preserves depth two and essentially the input-variable exponent. It distinguishes **decision** from **exact counting**, and a small set of exceptions from their true algorithmic cost. Take a depth-two circuit S(x)≥T, where S is a signed weighted sum of linear threshold outputs. Strict and weak bottom gates are allowed. The retained top comparisons are weak. For rational inputs all encodings stay polynomial-bit. The construction uses the classical monotone slice idea (see [Austrin–Risse, Claim 26](https://drops.dagstuhl.de/storage/00lipics/lipics-vol264-ccc2023/LIPIcs.CCC.2023.31/LIPIcs.CCC.2023.31.pdf)), but it does not replace one threshold gate by a deeper monotone circuit.

## An exact affine slice compiler

Complement each bottom test carrying a negative top weight, flip that weight, and translate T by the resulting constant. This preserves the circuit function. With arbitrary real coefficients, complement swaps strict and weak inequality after negation; no imaginary epsilon convention is needed. With rational coefficients, clear denominators so a strict integer inequality can instead be a weak inequality with a unit shift. For an all-weak arbitrary-real explicit model, if needed find the largest attained score strictly below a bottom threshold by a two-list sorted meet-in-the-middle, in poly(input)·2^ceil(n/2) time; then its complement is a weak inequality at that attained predecessor (or the constant false case). Polynomial-time compilation below assumes strict/weak or rational encoding.

Write the normalized score as S=Σ_j c_j g_j with c_j≥0, W=Σ_j c_j, and assume 0<T≤W; outside this range the answer is trivial. Let P be an integer linear form with strictly positive coefficients, and t an integer. For each original gate with affine residual h_j=a_j·x−b_j, replace h_j by
```text
 h_j + K(P−t)
```
and test with the original strict or weak sense at zero. Choose a common K above B=max_j(|b_j|+Σ_i|a_ji|). Each new bottom normal is strictly positive in every coordinate. With P coefficients at least 1 and K large enough, every new normal has each coordinate within any requested relative ε of the common vector K·coeff(P). Exponentially small ε with polynomial log(1/ε) is allowed for rational input. Below P=t all modified gates return 0, above P=t all return 1, and on P=t they equal their originals exactly, including ties.

## Decision and parsimonious counting with one exceptional gate

For unweighted P=|x|, run the following circuit construction for each t=0,…,n. To keep all top weights nonnegative, give the antitone guard [P≤t] weight L=W+1 and set the output threshold to L+T. Below t only the guard contributes, which falls short; above t the original monotone score has saturated at W<L+T and the guard is absent. Exactly on the slice the original label is preserved. There is at most one antitone bottom gate, whose normal uses only equal weights. Alternatively keep all bottom gates monotone and subtract L[P≥t+1], leaving the top threshold T. Now there is at most one negative top coefficient and all bottom normals are arbitrarily close to the same positive all-ones direction after uniform scaling. Both variants use at most m+1 bottom gates. OR the decision answers or sum the counts across the n+1 disjoint slices. This preserves n and any worst-case exponential saving, up to polynomial factors.

A single parsimonious instance uses r=ceil(log₂(n+1)) new bits y, P=|x|+bin(y), and t=n. For each x exactly one y satisfies P=n, namely bin(y)=n−|x|. The two guard variants therefore preserve the number of witnesses with only O(log n) extra variables. Their common positive direction in these padded instances is weighted by the coefficients of P.

For a low-influence guard version append s≥1 extra bits z and use P=|x|+bin(y)+(n+1)|z|, still with t=n. The unique slice completion now includes z=0. Under the uniform measure, the total influence of [P≤n] is at most
```text
 (n·2^(−r) + r + 2s)·2^(−s).
```
Each original x bit changes the guard only when z=0 and there is exactly one y for the remaining fixed x bits; each y bit requires z=0; each z bit requires all other z bits zero. Thus s=O(log n) can make the bound smaller than any fixed inverse polynomial while retaining a single parsimonious instance with n+O(log n) variables. This is not a claim about the influence of the full output label or about exponentially small total influence with only logarithmic padding.

## Exact counting needs no exception at all

Drop the guard and use the nonnegative normalized score threshold T. The full circuit is monotone, with output 0 below P=t, the original label on P=t, and 1 above P=t. The above-slice count is known independently of the input circuit. For the unweighted n-variable case, subtract Σ_{j>t} binom(n,j) in each of the n+1 counts. For the single weighted padded instance (without z), the number of above-slice assignments is
```text
 2^n(2^r−1−n) + n·2^(n−1).
```
Indeed, for each x of Hamming weight j, exactly 2^r−1−n+j possible binary y values lie strictly above n; total Hamming weight over all x is n·2^(n−1). Subtraction recovers the exact unrestricted count. The transform is not parsimonious without the guard, and merely testing satisfiability of this fully monotone circuit is trivial.

## Consequences and checks

An exponential exact-counting saving for **all** fully monotone depth-two threshold circuits, even restricted to the arbitrarily close positive normals above, would give the same exponent saving (up to polynomial factors) for general depth-two threshold #SAT. The analogous decision consequence holds for either one-exception variant. Thus near-common normals, output agreement of every bottom gate off a single Hamming layer, or even a single arbitrarily low-influence antitone guard do not isolate an easier worst case by themselves. This is a quantitative reduction, not a time lower bound, unconditional fast SAT algorithm, or P vs NP result. It deliberately does not assert priority over the classical slice idea.

The exact finite replays check both guard conventions, the parsimonious padding, the fully monotone count offset, and the guard influence estimates; the integer affine-slice and signed-guard implications are separately checked in Lean. The independent rational replay checks 254,592 padded comparisons, 699 unweighted slices and 1,027 influence coordinates. The second replay checks 133,124 literal layer assignments, 201,020 padded assignments and count offsets, and 265 influence coordinates. The full compiler and asymptotic consequences are written proofs, not full Lean formalizations.
