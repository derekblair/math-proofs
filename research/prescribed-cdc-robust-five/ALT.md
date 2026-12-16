# Independent cut-envelope replay for the robust five-mark proof

The main five-mark proof uses maximal attainable complementary cut
pairs separately at each marked bipartition. This checker instead
over-approximates by **one componentwise maximum cut array** for every
flux profile. Attainable 32-coordinate cut vectors need not realize
these maxima simultaneously. This only increases potential cuts and
therefore cannot exclude a real robust obstruction.

For every thin or one-level rich-birth profile, first initialize the
leaf cuts. Propagate componentwise maxima after each fork. The two
complementary coordinates in the fork formula are monotone; their
upper bounds can consequently be used independently. Mark
permutations transport an array, and updates symmetrize over the
mark stabilizer of the box's flux profile. Increasing flux-profile
cardinality gives the same topological stratification as the main
proof. Every same-cardinality cycle is saturated before progressing
to larger profiles. The supplied thin table is checked under all
pair products; any missing thin product is fatal.

The final search sorts representatives by mass for a different order,
covers every simultaneous-label orbit of unordered splits, and
tests exact disjointness and all 30 componentwise cut inequalities.
A candidate is acceptable for the three-arm contradiction if one
side is a rich birth of size greater than 128 and the other is thin
of size at most eight. For candidates outside that envelope, the
checker additionally asks whether the exact XOR sumset projects
surjectively after **each** possible merge of two marks. This extra
test is a necessary condition by the fixed-stem robust four-mark
relative theorem. No such outside candidate passes.

The two C++ checks share the flux-table representation. To audit
that common piece independently, opcheck.cpp uses direct five-mark
palette recoding instead of the symbolic formulas for all 65,536
oriented singleton products, all 30,720 mark-action entries, and
800 dense literal pair-enumeration checks for the bitset fork and
XOR convolution.

Run:

    g++ -std=c++20 -O3 -march=native altcheck.cpp -o altcheck
    ./altcheck states.txt 2>&1 | diff -u ALTCHECK.log -
    g++ -std=c++20 -O3 opcheck.cpp -o opcheck
    ./opcheck

The main proof and their shared prior robust four-mark theorem
are in the main five-mark package. This is independent numeric
cut arithmetic, not an end-to-end Lean proof or a claim to
eliminate any case with six or more marks.
