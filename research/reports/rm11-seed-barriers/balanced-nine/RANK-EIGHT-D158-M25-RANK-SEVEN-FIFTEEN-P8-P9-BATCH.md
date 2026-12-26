# Five further eight- and nine-active-point cases excluded

Exact external computation excludes five more slots for the
rank-seven short side of the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

| Slot (q-p-a-z-h) | Inactive-side representatives | Sealed shards | Exact lift branches | Pins |
|---|---:|---:|---:|---:|
| 0-8-0-67-1 | 321 | 86748 | 88665431 | 17202 |
| 0-8-0-127-1 | 2 | 169 | 172020 | 490 |
| 1-8-0-127-1 | 8 | 1337 | 1363498 | 15194 |
| 1-8-1-127-1 | 2 | 302 | 308109 | 1416 |
| 0-9-0-79-0 | 43 | 20019 | 20479667 | 6246 |

Both opposite-side implementations returned zero live pins for all nonempty cases. The independent Walsh audit confirmed:

- 0-8-0-127-1: 490 pins; 256 direct Walsh controls; [(0, 490), (1, 490), (2, 490), (3, 490)] opposite quota calls.

- 0-8-0-67-1: 17202 pins; 256 direct Walsh controls; [(0, 17202)] opposite quota calls.

- 1-8-0-127-1: 15194 pins; 256 direct Walsh controls; [(1, 15194), (2, 15194), (3, 15194)] opposite quota calls.

- 1-8-1-127-1: 1416 pins; 256 direct Walsh controls; [(1, 1416), (2, 1416), (3, 1416)] opposite quota calls.

- 0-9-0-79-0: 6246 pins; 256 direct Walsh controls; [(0, 6246), (1, 6246)] opposite quota calls.

The [coverage ledger](m25-r7-k15-coverage-p8-p9-batch.tsv) indexes
115 of 128 exact exclusions; seven eight-active-point and six
nine-active-point slots remain. These are exact external computations,
not Lean certificates or a solution of the full open problem.

For each archive, concatenate the listed parts in order and
base64-decode. Extract and run bash replay.sh with Python 3 and
a C++20 compiler. Live computation and terminal audits passed;
full independent reruns from these extracted archives remain pending.

p8 archive SHA-256: 1a39886c5930938256e7d3e7b12ee18b70d8c26045eac8a4497164672b30b4c8.

- [00](m25-r7-k15-p8-1012-part-00)

- [01](m25-r7-k15-p8-1012-part-01)

- [02](m25-r7-k15-p8-1012-part-02)

- [03](m25-r7-k15-p8-1012-part-03)

p9 archive SHA-256: e909128427df725c3df06e71abc934c27698ec859bf1cc440eb9b1706a029143.

- [00](m25-r7-k15-p9-1012-part-00)

- [01](m25-r7-k15-p9-1012-part-01)

- [02](m25-r7-k15-p9-1012-part-02)
