# Spare-incidence restrictions in two support-29 profiles
Both packets use the same surplus-six local-chart regime and exact definition of spare lows.
- 91011-PROOF.md proves the general ordinary incidence charge and excludes the pure-P zero-spare case for the profile (9,10,11).
- 101010-PROOF.md uses the ordinary part of that charge to exclude pure-P with zero, one or two spares for (10,10,10), and all three all-high exceptions in pure-P without a spare bound.
Neither packet excludes the entire profile, proves an ambient order-62 theorem, or is end-to-end Lean.
Replay with Node v24.22.3:
    sha256sum -c SOURCE.sha256
    node 91011-control.js | diff -u 91011-REPLAY.log -
    node 101010-control.js | diff -u 101010-REPLAY.log -
