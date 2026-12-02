# Seven further exact nonadjacent-pair status exclusions for (9,10,11)

Under the hypotheses, local atlas and exact signed-completion algorithm frozen in the original 41-status checkpoint (manifest SHA-256 `a42274da4bab7e52694105c85834aa1324a02c1561b31ca275c532aca3353a10`), run the unchanged two-mode control for
```
010 110 210 310 120 220 130
```
where positions record the F-edge statuses on the exceptional pairs of degrees 9–10, 9–11, and 10–11 in that order, with alphabet absent/low/mid/high. These seven had 2,105 normalized raw skeletons and 200 passed the local signed skeleton gate. Both injectors produce exactly the same 373 full signed words, comprising 58 exact fixed-exception signed-isomorphism classes. The two final completion modes both reject with 268 visits, maximum 19 vertices, no cap branches and no complete terminal graphs. The Fano flag positive control passes both modes, and the independent roster generator checks the raw counts, full signed set hashes and mode statuses. This exact run finished under Node v24.22.3 in about 34 seconds.

Together with the first 41-status checkpoint and adjacent-pair sidecar (manifest `5e2da137e9220db429b4c84b260edef60c715f374daec0a53ea7d7c79cf4d682`), this excludes 58 of the 64 exact typed words. Exactly these six remain outside the proved scope:
```
300 020 320 030 230 330
```
This sidecar reuses the byte-exact original checker; stage its `control.js` and `roster.js` next to this packet. No full profile, support-29, Erdős #151 or end-to-end Lean claim.
