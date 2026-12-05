Stable deficit 17, zero incoming excess: the exact 13,909,481 formerly
untreated pure-outward words are closed at actual host63 and lift to
larger orders. This does not cover positive incoming excess, finite
order≤32, or the unrestricted Sumner conjecture. See PROOF.md/AUDIT.log.
The exact source plus audit is not an end-to-end Lean formalization.

Run `sh replay.sh` with Node.js, Python 3, and GNU coreutils. It regenerates
the weighted direct census, compressed core witnesses, exact literal
remainder and all certificates, and verifies the independent grouped and
literal audit. The largest capped Node process uses up to 3 GiB of
old-space; computations run sequentially. The evidence tarball stores
the exact generated controls so the audit can be rerun without the
search by extracting it with the source tarball and running
`sha256sum -c OUTPUT.sha256 && python3 -B audit63.py`.
