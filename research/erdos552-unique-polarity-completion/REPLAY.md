# Replay

```sh
node replay.js
node matrix-identities.js
```

Exact reconstruction and witness controls: `{"fixtures":56,"vertices":21704,"individuallySafeEdges":61,"falseNonedges":7482324,"recoveredLines":192,"restoredIncidences":828,"retainedNuclei":28,"deletedNuclei":28,"extremalCases":9,"sharpCases":3}`.

Matrix identities: 1,024 simple graphs on five vertices; 20,480 exact checks. The scalar controls do not test the leading constant or benchmark fast matrix multiplication. These finite controls support the proofs but do not replace them.
