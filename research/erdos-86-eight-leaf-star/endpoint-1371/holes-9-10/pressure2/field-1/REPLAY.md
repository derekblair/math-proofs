# Reproducing the profile-5 check

This is source and evidence for the single pressure-two field-1 profile in the 9/10-hole normal form at score 1,371. See SUPPORT-AUDIT.md for exact coverage, orientation, and the scope of the moment and geometric hypotheses. The 1,370–1,371 interval is unchanged. There is no Lean claim or claim about unrestricted Erdős #86.

Use CaDiCaL 2.1.2, Python 3.11+ with assertions enabled, Bash, and a C++20 compiler with OpenMP support. Obtain the authors' official 18.txt described in SUPPORT-AUDIT.md. Once that fixed input is present, replay is entirely offline:

    sha256sum -c SOURCE-SHA256SUMS
    python3 package_checks.py
    CADICAL=/path/to/cadical JOBS=6 bash replay.sh /path/to/18.txt

Replay first checks both exact raw-support enumerations, both signed-neighborhood table implementations, both orientation enumerations, and every recorded survivor. It then re-generates the exact finite CNF for each survivor, produces fresh textual LRAT using CaDiCaL, verifies the traces independently in C++ and Python, and compares their hashes to CERTIFICATE-SHA256SUMS. Generated DIMACS and LRAT files are not mirrored here. Verified bulky traces may be discarded after SHA-256 logging, while failed or unexpected outputs are never accepted by replay. Set CHECK_REFERENCE_HASHES=0 only when using a different binary or solver build; it disables hash comparison, not certification. VERIFIED.txt records each independent checker result, not just solver exit codes.
