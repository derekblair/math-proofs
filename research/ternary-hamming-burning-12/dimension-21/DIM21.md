# The burning number of H(21,3) is 16

This argument treats only dimension 21 and does not constitute an all-dimensions or Lean lower-bound proof. The finite case was listed as open in [HB13](https://ideosphere.ai/papers/hamming-burn).

The three constant words cover at round 16, with radii 15, 14, 13. Otherwise a missed word would have at most 5, 6, and 7 occurrences of the three symbols, fewer than 21.

To exclude a round-15 cover, normalize the first three centres into five coordinate types (000,001,010,011,012). Their radii 14,13,12 give caps 6,7,8 on the matches of a missed word. Counting by capped nonnegative match increments gives 12,650 profiles. Exactly 6,437 leave at most 2,205,260,442 words, the volume of all remaining balls. The rest cannot be covered by volume alone.

## Product histogram certificates

For an individual surviving triple profile, choose one symbol histogram in each of its five coordinate types. The histogram determines the first three match counts exactly; all words realizing the histograms miss the first three balls. Across each block, take all permutations of the chosen tested-word histogram. The uniform distribution on their product is equivalent to choosing the block words independently. Its mass is the product of their multinomial counts.

For a later proposed centre, its match distribution within a block depends only on its symbol histogram. For fixed centre histogram and fixed tested-word histogram, enumerate 3-by-3 contingency tables, count each via the product of its row multinomials, and use the diagonal sum for the number of matches. Two rigorous ways to bound the mass of later balls are used:

* **Envelope:** For each block take the pointwise maximum of the tails over all centre histograms. This maximum is nonincreasing, with the same total mass at threshold zero, so subtracting consecutive tail values gives a legitimate dominating distribution. Independent convolution preserves domination: convolving one tail inequality with any fixed nonnegative distribution gives nonnegative sums of the old inequalities. Convolve the block majorants to bound each later ball.
* **Exact:** For each later radius maximize its intersection mass over the convolution of the block distributions arising from a fixed choice of centre histograms. Distinct radii can maximize at different choices; we use only a union bound.

Later radii 11 through 0 correspond to match thresholds 10 through 21. If the sum of independently maximized mass at those thresholds is below total mass then at least one word in this product misses every later ball.

## Complementary literal check

When no product histogram is recorded, reuse the dimension-18 method of capped first-three match-count DP and exact one-centre maximization, now for four more ball radii 11,10,9,8 (match thresholds 10 through 13). The computed maxima are independently valid per radius and are subtracted from the entire first-three remainder. The result must exceed 24,224,718, the volume of radii 7 through 0.

The replay reconstructs the literal maxima for their explicit profile list. Separately, the Node checker recomputes the first-three census and every weighted certificate using independently implemented exact finite distributions, checks the literal rows’ residual arithmetic, and verifies that the weighted and literal inputs partition all 6,437 difficult profiles with no omissions or duplicates. Its integer operations are within the exactly representable range: all coefficients are at most 3^21 and the summed upper bound is at most 12·3^21.

## Completed replay

Of the 6,437 difficult profiles, 1,558 use the stochastic envelope, 4,458 use the exact product histogram method, and 421 use literal one-centre maxima. The latter total 3,961,620 shapes, with minimum residual 185,377,193, above 24,224,718. There were no omitted profiles and no surviving admissible cover.

Run `bash replay21.sh` from this directory. This requires Python neither for verification nor for proof evaluation: the weighted certificate is supplied, checked by Node, and the complementary maxima are recomputed by C++17.
