# Expected 0.2395 exponent for exact cubefull-gap listing

For each fixed nonzero integer gap and fixed positive slack epsilon,
the construction lists every positive cubefull pair at that gap
with both entries at most X in expected
O_epsilon(X^(479/2000+epsilon)) bit operations. This is the same
model as the earlier 0.24385 bound. The gain is in recovering
solutions from mixed-bidegree components, not in the real
interval subdivision. No actual pair, end-to-end benchmark,
Lean verification, full existence result, or priority is claimed.

Read PROOF.md for the geometric and algorithmic argument. Replay
the exact finite-field rank checks and rational dispatcher via:

    python3 fiber_ranks.py
    gzip -dc certificate2395.json.gz > /tmp/cubefull-2395.json
    python3 certificate.py --read /tmp/cubefull-2395.json

The dispatcher uses the original McCormick upper planes for the
exponent (9/8) a g. It does not require the later real-jet rank
cap. Both replays use only the standard library. SciPy is used
only in optional certificate generation; no floating-point
result is trusted by replay.
