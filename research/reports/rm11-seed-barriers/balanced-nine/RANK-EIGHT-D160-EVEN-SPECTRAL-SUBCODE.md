# Even-code constraints on the remaining endpoint branches

This is an exact necessary-condition calculation for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). It does not prove the conjecture, eliminate a whole correction-count branch, improve half-distance 160, or give a Lean verification.

For eleven corrections, at least **44** (original affine rank eight) or **38** (rank seven) size-ten/eleven directions must have at most one correction pair, improving 36/30. If the XOR of all spectral points is not a spectral point, the bounds improve further to 52/46, with at least five **zero-pair** directions in either rank. Without the rank assumption, the minimum improves from 13 to 16. For thirteen corrections, the zero-column subcase now needs at least 21 size-nine/ten directions with at most one pair; the unconditional bound remains 13.

## The extra code

Let the spectral set be S in the eight-dimensional binary space, n=|S| odd, and z the XOR of its points. The even-weight subcode of its affine evaluation code has dimension eight. Index its words by linear forms d; the unique even evaluation for d is the vector of d(x+z) for x in S, because the XOR of the translated columns is zero. The dimension is eight by full affine span and is unchanged by puncturing a zero column.

In each original pair of complementary weights j,n−j, keep precisely the even member w. The frequency of w is therefore known. If E_w are the ensuing counts including the zero word, the number of zero columns is n−ΣwE_w/128, since each nonzero column is evaluated to one by 128 forms. This number must be either zero or one, and equals the indicator of z lying in S. Puncture that column when present. At the resulting length m, the degree-j Krawtchouk transform of E must be nonnegative and divisible by 256 for every j, now **including odd j**. The degree-one and degree-two counts must vanish: all remaining columns are nonzero and distinct. The existing quadratic sign filter can be evaluated directly as Σ E_w (−1)^(w/2).

## Exact replay

| Corrections | Spectral length | Affine moment profiles | After Gauss test | After even-code dual test |
| --- | ---: | ---: | ---: | ---: |
| 11 | 29 | 20,963 | 8,687 | 7,589 |
| 13 | 27 | 770 | 313 | 286 |
| 15 | 25 | 11 | 6 | 6 |

At eleven corrections, the previous size-nine cap and size-eleven residual filter leave 6,630 profiles; the minimum of 3c9+2(c10+c11) is 86. With a total of 55 pairs, at least ceil((86−55)/2)=16 of the size-ten/eleven directions have at most one pair. Combining with the previously enumerated correction pair histograms gives the rank-sensitive bounds above, retaining the number of single-pair directions as an additional cap when computing the zero-pair bound. At thirteen corrections the 107 profiles with a zero column require at least 60 size-nine/ten directions. At most 39 directions can carry two or more pairs, giving 21. No fifteen-correction improvement is claimed.

The script verifies these counts and uses 900 separately generated point sets to compare the direct translated evaluation words and zero-column indicator against the folded reconstruction. This does not assert realizability of the optimizing profiles.

```bash
python3 rank-eight-d160-even-spectral-code.py
```

The direct W11 replay archive is separate from this distribution argument. The latest audit lists 236 registered signed rows with complete terminal zero results, with 154 rows not terminal in the direct ledger. The separately certified 381-orbit W77 row is not implicitly added to that ledger. A provisional W13 launch has 147 distinct full-affine-rank signed size-nine/ten rows from the scalar moment screen. It is not a complete W13 argument: deficient-rank shapes are outside this launch, and uncompleted full-rank replays do not count as exclusions.
