# The remaining 3,070 normalized short signings give exactly six orbits

In the 31-point, rank-five, minimum-ten subcase, the earlier support bounds leave short Walsh support sizes 11 and 14. The 3,070 surviving rows, counted with one fixed affine basis and its signs normalized, reduce to **six** short signed representatives. There are two at support size 11 and four at size 14. This classifies the remaining *short* signings only; it does not exclude any of the six or prove that any extends to a full configuration.

| Short Walsh support | Spatial support mask | Negative site mask | Distinct fixed-basis normalizations |
|---:|:---|:---|---:|
| 11 | 0003033f | 00000000 | 15 |
| 11 | 000f8117 | 00008000 | 80 |
| 14 | 0003035f | 00020200 | 1,080 |
| 14 | 0003059f | 00000080 | 1,170 |
| 14 | 00031557 | 00001440 | 500 |
| 14 | 00178117 | 00008000 | 225 |

Bit $x$ is the spatial site $x$ in the five-dimensional tangent, encoded in binary. A sign not in the negative mask is positive on the support. Translations, invertible linear maps, and multiplication of signs by an affine character define the equivalence. In unsigned data a sign character changes nothing. In signed Walsh data it translates the frequency; invertible linear maps permute frequencies, and translating the spatial data multiplies coefficients by a sign. These transformations extend from the tangent to the ambient space, so it suffices to search for opposite sides against these six fixed signed short configurations.

## Exhaustive check

The [standalone C++20 replay](short-signed-orbits.cpp) scans all 239,200 ways to add four sites to the fixed six-site affine basis and sign the added sites. It independently computes each Walsh value by a direct character population count rather than the radix-two transform in the earlier census. It retains the 95 rows of size 11 and 2,975 rows of size 14.

For a representative, pick its ordered affine basis by taking any support point as origin and adding differences outside the current span. For each such basis there is exactly one affine map taking its ordered sites to the fixed basis. There is then exactly one affine character making all six fixed signs positive. Conversely every fixed-basis row in the representative's orbit must arise in this way, because the inverse images of the fixed basis are an ordered affine basis of the representative's support. The replay checks that every enumerated normalization is in the original census with the same short Walsh support, and that each row is removed exactly once. This proves both coverage and distinctness, rather than just grouping by coarse invariants.

```sh
g++ -std=c++20 -O3 short-signed-orbits.cpp -o short-signed-orbits
./short-signed-orbits
```

This is an exact external census, not a Lean proof. It is one reduction toward [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), which remains open here.
