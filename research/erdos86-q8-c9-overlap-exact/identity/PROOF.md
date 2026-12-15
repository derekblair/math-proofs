# Exact excess budget for the nine-crossing split

Use the existing mixed E41 notation. At a focal axis with nine crossings, let C be the projected Q7 crossing edge set, D=dC the symmetric difference of internal even squares, and U the overlap of those two facet sets. The eight axis counts sum to 82.

Fix a projected direction h. Write z_h for the number of h-edges of C, Z_h for their common-fiber labels in Q6, and e_h for the number of induced Q6 edges in that fiber set. The h-edges alone create the boundary of Z_h, of size 6z_h-2e_h, as the h-squares of D. Each other C-edge hits one h-square; each such square has precisely two available non-h edges. Put d_h for the number hit twice. The set hit once has size 9-z_h-2d_h. Put t_h for the number in this set that are outside the fiber boundary. Xoring these once-hit squares subtracts 9-z_h-2d_h and then adds 2t_h to the original boundary size. Adding the z_h focal-and-h crossing squares and both internal-facet contributions gives the exact identity

    c_h = 8 z_h - 2 e_h - 9 + 2 (d_h + t_h + inc_h(U)).

Assume now every axis has at least nine crossings and the counts are all odd, as for the surviving mixed no-small-crossing slice. Relative to nine, each remaining axis spends a nonnegative integer number of two-crossing units, and the total is five:

    sum_{h projected} [4 z_h - e_h - 9 + d_h + t_h + inc_h(U)] = 5.

In particular if z_h=4, then any candidate has e_h>=2 and d_h+t_h+inc_h(U)<=e_h-2. If e_h=2, all three nonnegative quantities vanish, h has exactly 19 crossings, and every other axis has nine. These are inexpensive exact local consequences of the global axis counts and may be applied before or during overlap decoding. They do not give a W16 exclusion and do not remove the no-small-crossing premise.

The standalone Python control checks the identity on 1,155 directions over 165 fixed synthetic fixtures, including constructed duplicate-hit and outward-hit cases. Most synthetic fixtures need not occur in a realized E41 signing; the exact identity is independent of that realization.
