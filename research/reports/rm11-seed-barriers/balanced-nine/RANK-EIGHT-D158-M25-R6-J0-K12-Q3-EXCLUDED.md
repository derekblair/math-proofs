# Rank-six class-zero count twelve: quota three excluded

The minimum-cut-eight 25-point chart at half-distance 158 and weight
136 has no rank-six, class-zero short-side correction of count
twelve with exactly three corrected centered-zero sites. Quotas
zero, one, two and six are also excluded by separate exact
calculations. Quotas four and five are not addressed by this
exclusion. This is not an end-to-end Lean proof and does not
resolve Lou–Xu–Wang Open Problem 1.

An independent group expansion covered all 121,440 signed
zero-site triples in the 410 atlas cases. Fix each signed triple,
subtract its Walsh part from the base, and exhaust the remaining
nine sites with their prescribed base signs using a four-plus-five
join. The conditional prefix symmetries preserve the signed triple.
Every one of the 410 cases terminated. Direct integer-character
checks covered the 13,787 emitted pins at all 128 frequencies.
The separate signed group expansion independently assigned all of
them to exactly one of 7,596 orbit representatives. The optimized
and plain opposite checks each rejected all 9,600 quota tests.
There were no survivors.

For replay, reconstruct the higher-quota atlas and existing
checker as described in the adjacent reports. Compile the fixed
quota and signed-orbit programs, and run the drivers after
stripping the source prefixes:

```sh
bash run-k12-fixed-quota.sh 3 $(seq 0 409)
bash run-k12-q3-final.sh
```

The attached orbit bank is one xz stream, reconstructed by
base64-decoding the numbered parts separately then concatenating
them in order. Compressed SHA-256:
`2ddeac631ea7ec2390115ba3edf26ee5838360395e850c38a3e2354858df49b5`.
Decoded text SHA-256:
`6bed432c3dc278349565bea6c71cffff7ce66b679498a2b85948a9d1d72ea97d`.
