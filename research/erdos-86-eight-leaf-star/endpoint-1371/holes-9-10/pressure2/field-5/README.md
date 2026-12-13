# Pressure-two profile 2 in the 9/10-hole split

At score 1,371 for the prescribed eight-leaf star in Q9, this appendix excludes **pressure-two field profile 2**, the one with a unique occupied field-5 site on the nine-hole shore. It does not exclude pressure-two profile 5 (unique field 1), pressure four or the global endpoint. The interval remains 1,370–1,371.

The moment census uses field counts on the two shores, as in the companion zero-pressure appendix. For profile 2 the nine-hole shore has 37 field-2, 75 field-3, six field-4 and one field-5 occupied vertices. The ten-hole shore has 36 field-2, 72 field-3 and ten field-4 occupied vertices. The pressure **measured on** the ten-hole shore is zero; that measured on the nine-hole shore is two. Three holes adjacent to any vertex would produce at least four units of pressure (one there and three at alternate pair midpoints). Hence all q are at most two, every colliding pair of ten-shore holes contributes exactly two units at its two common neighbors, and there is a unique such pair; no other distance-two hole pairs occur.

## Forced location and signs of the anomaly

Let h,h′ be the unique pair, with shared neighbors u,v. Put δu=t(u)−3 and δv=t(v)−3; each is ±1 since q(u)=q(v)=2 and the occupied even types are 2,4. If the field-5 anomaly touches neither h nor h′, their other neighbors all have field 3 (q=1, and all ordinary odd fields on the nine-hole shore are 3). Subtracting three times the ordinary signed equation from the weighted one at either hole yields σ(h,u)δu+σ(h,v)δv=0 and the corresponding equation for h′, so the square has sign product +1. Full frustration makes its sign product −1. Therefore the anomaly touches one of h,h′, but it cannot touch both (the shared neighbors have even q).

A Hamming isometry sends the ordered hole touching the anomaly to mask 1, the other to mask 2, and the anomaly to mask 5. Indeed send the two coordinates in h xor h′ to the two lowest coordinates, the separate anomaly step to bit 2, then translate to put h at 1. This isometry preserves the parity shores and transports the canonical frustration up to a vertex gauge. The shared vertices are now 0 and 3. Use the retained spin vector f in the canonical signing, with f=0 at holes and f(0)=+1 by global sign choice. The weighted residual at hole 2 is δu f(0)+δv f(3)=0, and at hole 1 it is δu f(0)−δv f(3)−(t(5)−3)f(5)=0. Thus f(3)=−δuδv and f(5)=2δu/(t(5)−3). The same orientation identities also apply to the separate field-1 profile, but no conclusion about that profile is drawn here.

For the independent three-way check, translate by xor 3 then swap axes 0 and 1. It fixes 1,2,5 and exchanges 0,3, so the ordered field pair at 0,3 can be normalized to (2,2), (2,4), or (4,4). This is an orbit normalization, not a symmetry assumption on signs. The unsplit proof does not use this three-way case division.

## Replay

The unsplit case imposes the exact integer field equations Af=t f, exact type counts, the sound local weighted signed-sum conditions from A²=8I, modular switching conditions, and the forced orientation above. Each of the three split cases already fails with only the local field and modulo-four constraints, not full exact edge counts. Every source-regenerated DIMACS file was byte-compared with its original pre-proof replay input. All four CaDiCaL 2.1.2 positive-hint textual LRAT traces passed separate C++ and Python checkers.

Run CADICAL=/path/to/cadical bash replay.sh with Python 3 (assertions enabled) and a C++20 compiler. Set CHECK_REFERENCE_HASHES=0 only for a different valid solver binary/trace. This doesn’t disable either proof checker. No generated DIMACS or LRAT files are included. Other generator options are not claims.
