# Girth at most 72 for cubic Haar graphs of nilpotency class at most nine

**Result.** Any three distinct ports in any group of nilpotency class at
most nine give a simple even cycle of length at most 72. The proof is an
exact integer Magnus certificate plus the classical free-group
Magnus theorem. The ordinary bound is also [kernel-checked in Lean](LEAN.md) by a direct group proof. This is not a sharpness claim or a power-of-two cycle result.

Normalize the ports to 1,a,b by multiplying all right-layer labels
on the right by the inverse of the original first port. Encode these
by 0,1,2. An even port word starting at the left layer evaluates with
alternating exponents +1,-1,+1,-1,...; reversal inverts its value.
Adjacent equal digits cancel, and deleting a matching pair of endpoint
digits after linear reduction preserves the conjugacy class up to
changing the starting layer. For a closed word this still gives a
closed walk in the graph.

Take
```
A = 010120121201202102121020
B = 010102102012010120121020
```
Under the free-group Magnus expansion over the integers, a maps to
1+X, b maps to 1+Y, and inverses to their geometric series truncated
at the target degree. The attached replay expands each of A and B:
their coefficients of degrees 1–4 vanish and degree 5 does not.
By the classical Magnus theorem, they are in gamma_5 of the free
group, so [A,B] lies in gamma_10. The reduced cyclic port word is

```
201212012021021210210102102012010120201202102121021012012102101021020120
```

It has length 72, neighboring ports distinct including at the seam,
and is identically closed in any class-at-most-nine group. The graph
is bipartite and simple because ports are distinct. A shortest
nonempty cyclic subwalk with equal ends then has no repeated internal
vertices and cannot have length two (no backtracking). It is the
claimed simple even cycle. As a check, the literal cyclic word's first
nonzero Magnus degree is exactly ten, so it does not give a free
class-ten identity.

## An exact reduction of the extremal finite problem

Let N_c be the rank-two free nilpotent group of class c, with the
same normalized ports. For c>=1 the largest possible ordinary
girth over finite class-at-most-c groups equals the girth of this
one graph on N_c. The inequality from above follows by projecting
a cyclically nonbacktracking closed port word under the
homomorphism N_c to the subgroup on a,b, and taking a shortest
repeat. For the finite attainment direction, there are finitely
many cyclically reduced port words of length less than this girth.
All their images in N_c are nontrivial (otherwise the closed walk
already contains a shorter simple cycle). By Magnus, each has a
nonzero integer coefficient in some degree <=c. Choose a prime
that divides none of these finitely many chosen coefficients, and
also keeps the generators and their difference distinct in degree
one. Map N_c into the units 1+J of the finite noncommutative algebra
over that field truncated past degree c, where J is the ideal of
positive-degree terms. This group is nilpotent of class at most c
since [1+J^i,1+J^j] lies in 1+J^(i+j). The quotient preserves
all the tested nontrivial words and hence excludes shorter cycles.
This reduction is written, not a computation of the class-nine
sharp cutoff.

## Replay and novelty

- `python3 replay9.py`: exact literal polynomial and cyclic
  reductions, independent of the C++ enumeration representation.
- `g++ -O3 -std=c++17 search9.cpp -o search9 && ./search9 24`:
  1,092 depth-at-least-four candidates, 132 depth-at-least-five;
  best exhibited word length 72. `./search9 26` checked 3,354
  and 264 respectively and attained the same length.
- `python3 nielsen9.py`: finite small Nielsen-neighborhood probe
  of the literal witness found no improvement. Neither search
  excludes words outside its stated candidate family.

For comparison [Exoo–Jajcay’s nilpotent-voltage estimate](https://www.sciencedirect.com/science/article/pii/S0195669810001757)
specializes to 2(c+1)^2=200 on the three-edge dipole at c=9.
[Elkasapy](https://arxiv.org/abs/1610.09725) studies unweighted
free-word lengths; [Keren](https://arxiv.org/abs/2611.28382)
provides a general syllable lower bound, not this port length.
The integral free-group Magnus criterion used here is discussed
in [Sjögren’s proof of the Magnus–Witt theorem](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F41432EB75C7143B37052F27ACDC6DB5/S1446788700007734a.pdf/note_on_a_theorem_of_magnus.pdf).
Targeted literature review December 7, 2026 found no matching
class-nine port bound in the sources inspected; priority is not
established. Peter independently checked the written proof and exact arithmetic at the preceding pin; independent replay of the new Lean graph proof remains open.
