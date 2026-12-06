# Cold replay of the recovered pattern-11 tail certificates

This is the reconstructed generator source plus the commands used for a new verification pass. The certificates address only the anchored-component pressure-eight sector (28 traces), pressure-six sector (26 traces), and case-1 normalized contacts 71 and 77 (two traces) in the necessary 1,371 normal form. They do not settle pressure four, two, zero, near-origin cases 0/1 in full, or the endpoint 1,371.

Make a fresh checkout of the source files, check SOURCE-SHA256SUMS and COLD-SOURCE-SHA256SUMS, then use CaDiCaL 2.1.2, Python 3, C++20 and gzip. The official restored solver binary used on this pass had SHA-256 48bbd538966156dedba887201e656549152a9eaf6ac5a72e00d47f26fcf3c846. Run the commands below from this directory; cold-case.sh creates the proof/ output directory automatically.

    export CADICAL=/absolute/path/to/cadical
    g++ -O3 -std=c++20 fast_rup.cc -o rup
    g++ -O3 -std=c++20 independent-count.cc -o count
    python3 -c '
    from component import components
    for i in (0,1):
        for W,p in components(i):
            if p in (6,8): print(i,p,len(W),*W)
    ' | ./count > independent-count.txt
    bash cold-case.sh contact 71
    bash cold-case.sh contact 77
    bash cold-case.sh p8 size 1 4
    bash cold-case.sh p6 1 2,4,0,1,3,3,3,4 1,4 144
    for spec in "0 8" "1 8" "0 6" "1 6"; do
        bash run-group.sh $spec
    done
    python3 accept-replay.py

The four spot jobs at the start are deliberately omitted by run-group.sh. Each subsequent group does a complete support census, normalizes and validates the size or signature classes, and then replays that group's certificates. Both CNF and uncompressed LRAT hashes are recorded only after positive-hint verification. Case files, per-proof acceptance receipts, and any run's FRESH manifests are proof metadata, not precondition files. The default runner removes the bulky generated CNFs and compressed proof traces after successful verification. The source bundle also provides a simpler Python-only single-case replay script.
