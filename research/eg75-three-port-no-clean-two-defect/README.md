# Order-75 no-clean nonpure cores: complete exclusion

The baseline Hoory, walk-moment and exact typed port-count [replay](../eg75-three-port-no-clean-single-defect/README.md) excludes 22 of the 24 nonpure triples numerically. The remaining (34,31,92) single-defect triple is excluded by the [adjacent analytic proof](../eg75-three-port-no-clean-single-defect/single-d75.md). This [two-defect proof](PROOF.md) rules out the last (33,31,91) triple, including the possible absence of full outside lines at a radius-four neighborhood. Thus all order-75 stripped no-clean cores with a degree-two minus line are excluded. Pure-minus cores, clean hexagons, and order 75 overall are not addressed.

Run `sha256sum -c SOURCE.sha256` and `python3 control.py | cmp - REPLAY.log`. The independent integer replay checks 20 Hamming families, 27 double-incidence combinations, seven exterior profiles, and 8,868 port-degree inequalities. The geometric proof is analytic and is not itself Lean-verified.
