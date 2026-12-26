# Two-probe localization on nine vertices

**Scope:** necessary constraints at the 253/10000 sparse-half target. These constrain nine-vertex lifts, but do not prove infeasibility or a general bound. No Lean result or priority claim.

Condition on three labeled roots. Let f and g describe two probe tests, each equal to 29 minus 80 times the indicator of adjacency to a strict majority of a specified odd subset of the roots. Either conditional expectation is nonnegative: the accepted vertices are independent and the target implies independence mass at most 29/80 (see [the cap derivation](MAJORITY-ROOT-LOCALIZERS.md)). Use two independent two-vertex extension flags, and two independent one-vertex probes. All four blocks are mutually independent conditional on the roots. For any flag scoring vector v,

    E[(f(probe 1)g(probe 2) + f(probe 2)g(probe 1)) v(flag 1)v(flag 2)]
      = 2 E[f] E[g] E[v]²

conditional on the roots, which is nonnegative. Averaging over a chosen root type gives a positive semidefinite condition at order nine. Symmetrizing the product allows grouping the probe pair without an ordering convention. Taking f=g also gives a universally valid square, even when the independence cap is not assumed. Sampling with replacement and finite blowups justify translation to induced host coordinates in the limit.

The exact grouped table contains 9,452,762 transitions (three root types, two unordered private flag pairs and an unordered probe pair). On one arbitrary ninth-order lift of an earlier eight-vertex numerical iterate, all 30 tested blocks had a negative direction. Three directions were rounded to integer flag scoring vectors; direct exhaustive re-counts matched the selected coefficient in each case. The [standalone replay](check-two-probe-deck.py) covers 1,088,640 relabelings. These data reject that lift, not every lift of its marginal.

The current feasibility search keeps the eight-vertex marginal and the nine-vertex lift as separate variable vectors, linked by sparse exact deletion counts. Fixing the latest tested marginal, the cutting-plane run continues finding negative ninth-order directions; no global certificate is yet available.
