# Six marks: common center with supports (2,5,5)

Consider a robust marked cubic-tree quotient with six labels and a
common center, whose three arms support 2, 5, and 5 labels. A label
belongs to at least two arms. Each large arm thus omits a different
one of the two labels on the small arm.

If both large arms are horizontal-rich, the previously proved
[analytic two-H theorem](../prescribed-cdc-two-rich-arms/TWO-RICH.md)
gives a balanced coloring, regardless of the small arm. If neither
large arm has H, each is thin or a first V-only rich birth. The
[exact literal test](no-h/SMALL-255.md) checks all corresponding
large-arm candidates and both non-full two-label small profiles;
0 disjoint terminal pairs pass the cut bounds.

For exactly one large H arm, the [backwards certificate](one-h/ONE-H-BACKWARDS.md)
preserves the support tag and proves that no cut-feasible rich
birth can reach an endpoint obstruction by any number of inherited
H forks. The exact replay has 14,582 masks, 95,672,025 inverse
probes, and 7,520,132,733 rich-birth containment checks; 21,535
color fits leave zero compatible cut cases. Ordinary Lean checks
the inverse fork and clipped-cut equivalences, not the full
finite table. The earlier anchor-only sieve is insufficient and
is not used as a proof.

Together the cases settle the (2,5,5) common-center pattern,
not all six-mark inputs. Run `./replay.sh` with a C++ compiler
and Lean. It reconstructs the prior large inputs and generated
tables rather than storing duplicates. An optional argument gives
the absolute path to a pre-existing ordinary full five-mark
catalogue with the expected SHA-256.
