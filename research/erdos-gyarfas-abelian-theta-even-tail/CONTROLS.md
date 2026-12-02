# Negative and positive controls: #233 abelian theta lift

## Essential negative control: a rank-one collapse

Take the simple base theta with branch-path lengths (1,5,5). Both length-five branches have distinct private interiors. For every integer m≥1, put both nonzero theta voltage generators equal to 1 in Z/m. The resulting m-sheet cover is connected: a long branch forward followed by a short branch backward advances one sheet.

View the two parallel lifted long branches from U_i to V_(i+1) as one bundle. Each bundle alone contains the cycle of length 10. An A edge of length one connects successive bundles (for m=1 both ends lie in the same bundle). For m≥2, a simple cycle using an A edge projects to a closed edge-simple walk in the ring of bundles, and thus uses every A edge. Within each bundle it follows one of the two length-five paths, giving 6m. For m=1 a cycle using the one A edge must use one length-five path, also 6m. Hence the complete simple-cycle spectrum is {10,6m} for all m, with no dyadic cycle. The cover degree is unbounded but e1−e2 is always killed. The degree-two subdivisions are essential scope: this is a counterexample to removing local injectivity from the theta statement, not a minimum-degree-three graph counterexample.

## Explicit positive control

For the same base (1,5,5), normalized A=B=6 and d=6. The dyadic witness is not claimed optimal. The notch template gives 256 via k=4, r=10, s=12 (H=9); all bounds hold and 2(60+72−4)=256. Any cover whose theta voltage kernel misses the nonzero box [−10,10] x [−9,9] preserves this literal simple cycle. The periodic symmetric cover with e1=e2 fails that local condition exactly as expected.

## Ran exactly

The companion JavaScript was executed under V8 and returned:
- 288 notched-coordinate geometry checks.
- 101,250 exact threshold representations on all a,b,c in {1,...,15} and 30 consecutive targets each.
- 3,375 literal weighted threshold lifts, verifying simple vertex sequence and exact length.
- 10 independently enumerated collapsed rank-one quotient cycle spectra.

The rank-one verifier uses a weighted multigraph internally only to contract private path interiors. This preserves simple cycles, including length-two branch cycles made of two distinct parallel paths, which expand to ordinary simple cycles in the actual graph.

Replay: `bash replay.sh`.
