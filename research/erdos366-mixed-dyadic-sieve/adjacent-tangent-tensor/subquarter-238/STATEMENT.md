# Expected 0.238 exponent for exact cubefull gap listing

For each fixed nonzero signed gap and fixed positive epsilon, the
same Las Vegas model lists every cubefull pair up to X in expected
O_epsilon(X^(119/500+epsilon)) bit time. This extends the 0.2395
weighted recovery result by accounting separately for each mixed
bidegree of total degree at most six. For all other mixed profiles,
the ordinary affine lift degree increases by at least 3 min(p,q)
over the (2,2) profile. No pair, end-to-end benchmark, Lean proof,
literature priority, or conjecture resolution is asserted.

The exact fibre proof uses 36 elementary Hermite-rank caps in the
cyclotomic residue model. The standard-library rational verification
replays 210,107 transcript entries, of which 197,984 are exact
positive-margin infeasibility certificates, across 76 closed cells.

    python3 fiber_degree_ext.py
    cat certificate238.part-* | xz -dc > /tmp/cubefull-238.json
    python3 certificate.py --read /tmp/cubefull-238.json

The reconstructed xz has SHA-256 given in ARCHIVE.sha256.
Optional generation may use SciPy; replay does not.
