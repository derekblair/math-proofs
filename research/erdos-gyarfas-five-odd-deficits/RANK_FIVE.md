# Complete five-contact parity rank types for a five-length spectrum

This is a structural companion rather than an additional exclusion
of entire poles. For a representative tree in one component outside
a longest route, list five contacts in order along that route. The
usual deficit has strict increase under proper interval nesting:
(d_{ik}≥d_{ij}+d_{jk}+2) for (i<j<k), so intervals of rank
(j−i≥2) have positive deficit. Parity is a difference of vertex
colors: (d_{ij}mod 2=q_ioplus q_j). The five available values
are zero and four positive deficits, with at least one odd.

For a normalized binary word (q_0=0), let (e(i,j)) be the
maximum count of monochromatic-rank-at-least-two intervals in a
properly nested chain in ([i,j]), and (o(i,j)) the count for
opposite-color intervals. Compute each number by taking the maximum
over the proper subintervals and then adding one exactly if the
outer interval has the chosen type. Each contributes a distinct
positive deficit of the indicated parity. This necessary screen over
the 16 normalized words yields:

| Number of positive even deficits | Allowed words |
| --- | --- |
| 0 or 1 | none |
| 2 | 01010 |
| 3 | 00000 |

The rank values are then forced, not just their colors. For 01010,
every adjacent pair lies in a larger length-three interval. Both
contain odd deficits, so these are the two distinct odd magnitudes
in increasing order. Every length-two interval lies inside the
length-four interval, both even and positive, so those are the
two distinct even magnitudes. Thus the ordered positive deficits
must have parity odd, even, odd, even; (d_{ij}=delta_{j-i})
and
[
  delta_2ge2delta_1+2,quad
  delta_3gedelta_1+delta_2+2,quad
  delta_4gemax(delta_1+delta_3,2delta_2)+2.
]

For 00000 every adjacent-to-extreme chain has four even deficits,
and the only available evens are (0,e_1,e_2,e_3). Thus (d_{ij})
takes these values by interval rank (1,2,3,4); the increasing
triple inequalities give (e_1≥2), (e_2≥e_1+2), and
(e_3≥max(e_2,2e_1)+2).
These are necessary conditions, not claims that all such assignments
are realized by actual graphs. The small table is reproduced
in the attached arithmetic audit. No Lean certificate is claimed.
