# One exact six-bit anchored-line check

This is a local interface calculation. It neither asserts a full six-mark flow theorem nor assumes that any intersecting root profiles intersect on a complete line. It uses the normalized stem A=01. The label loads have XOR A. Write a load as a pair `(p,v)` of high and low vectors, where p is even and v is odd. Let tau be the palette involution fixing A (it keeps p and replaces v by v xor p). At a fork with normalized parent A, one orientation uses the palette maps L=(0,2,1,3) and R=(0,3,1,2); the other is obtained by applying tau to the entire sum.

Suppose the left input contains a full old-A line on all marks except x. Its old high vector a is constant and zero at x; its low vector is any odd vector zero at x. For a fixed right twig load (q,w), the first fork orientation therefore contains precisely the fibre specified by

    output low     = a xor q xor w
    output high[x] = w[x].

These are formulas for the literal twig load, before recolouring. Replacing the twig by its explicitly tau-conjugate point yields the same set of fibres when the twig profile is tau-closed, but changes the formula for a fixed point. There are no further restrictions: L sends the old-A direction to B, so the output high can be any even vector with the indicated bit at x. Thus match to an arbitrary tau-invariant opposite profile is equivalent to intersection of **six-bit** codes (first five low coordinates, and high bit at x); the omitted sixth low coordinate is already determined by odd parity. The second orientation gives identical existence results by stability. This is exact for the union of the known line's two orientations, not merely a sufficient approximation of that union.

The opposite endpoint's code set can itself be calculated directly without materializing its 1,024-entry full load space: for each final orientation, project its recoded left and right inputs and take all XOR sums of the codes, then union the two resulting sets. These recoded input codes need not individually satisfy the final odd-low checksum: only the paired outputs do. For each code set a 64-bit word suffices.

Run `python3 verify_v_line_projection.py` for 1,600 literal independent controls (both positive and negative) and `lean VLineProjection.lean` for the generic ordinary-Lean saturation/involution extraction. The latter deliberately does not claim a Lean graph theorem.
