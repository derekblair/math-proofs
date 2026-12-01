# General boundary lemmas for oriented-tree embeddings

- [Rooted normalization at order 2k−3](NORMALIZATION.md) gives an exact exceptional-class correction for every k≥6.
- [Two pure-star attachments at host 4d+5](PURE-STAR.md) covers both branch orientations and both root positions for every d≥1.
- [Order-26 frontier](FRONTIER.md) explains which other shapes still fail the present queue bound; this is not an order-26 embedding theorem.

For the arithmetic and independent exceptional checks, run:

```sh
sha256sum -c MANIFEST.sha256
python3 parametric.py > replay.log
cmp replay.log PARAMETRIC.log
```

The structural embedding proofs are written, not verified in Lean. They make no priority claim.
