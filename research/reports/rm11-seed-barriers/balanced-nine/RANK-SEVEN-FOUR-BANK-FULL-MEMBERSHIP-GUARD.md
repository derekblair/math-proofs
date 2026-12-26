# Guard for the four-bank spatial join

A site belonging to all four channel supports can be a singleton core
site or an exceptional four-point fibre. Four-way membership alone
does not specify which sites are exceptional. The four-bank shortcut
is now enabled only for topologies without exceptional membership 15.
Other topologies use the complete three-bank placement enumeration,
which explicitly places every exceptional site.

A forced-order run at quotient size 12 hit the old core-cardinality
assertion. It produced no usable exclusion. Earlier recorded runs
used assertions, validated successful exit, and did not hit this
condition. This correction does not promote an interrupted run to
an exclusion.
