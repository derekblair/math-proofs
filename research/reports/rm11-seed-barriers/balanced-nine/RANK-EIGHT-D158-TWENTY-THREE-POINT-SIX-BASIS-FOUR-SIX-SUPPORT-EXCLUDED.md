# Four or six support corrections are impossible at distance 158

In the [23-point, distance-158 six-point affine-basis branch](RANK-EIGHT-D158-TWENTY-THREE-POINT-SIX-BASIS-AT-LEAST-EIGHTEEN.md) of Lou–Xu–Wang Open Problem 1, neither remaining correction count, 18 or 20, can have four or six corrections on the Walsh-support half. This is an exact finite exclusion, not a Lean proof or a resolution of the conjecture.

Fix the smaller support side using the known [four- and six-site normal forms](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-AFFINE-BASIS-AT-LEAST-SIXTEEN.md). Let B be its size and O=k−B the ordinary count. If Z is the number of zero centered cells on the ordinary half, e counts corrections at them and p is the total loss, then Z−O+e≥2k−22+4p. In the transverse case Z=22 and e≤p. For both support counts at k=18 or 20 the inequality is impossible even when p=0, so only interior radicals need a search.

For a fixed support shape, form its signed Walsh values U. Pairing the two low scalar palettes gives the exact ordinary Walsh menu. The ordinary Walsh value is 0 modulo 4, from the paired outside-hull palette and the ordinary XOR zero condition. Pair choices fix the ordinary low counts by integral inverse transform. The replay tests these signs and true occupancies, including any lost opposite-sign pairs in zero cells. It uses the capacity with the actual zero-cell count as the smallest possible loss.

No projected shape survives except three in the six-support, k=18, loss-zero census. A direct high-coordinate replay on those three gives 768 complete high lifts, 384 rank-six scalar phases, and no signed pins. Larger support counts and other branches are not resolved here.

Decode and unpack the [exact replay](w136-m23-min6-r5-small-support-complete-2345.tar.gz.b64), then run `bash replay.sh` with Python 3 and C++20.
