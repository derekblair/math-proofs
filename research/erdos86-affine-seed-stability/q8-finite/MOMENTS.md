# Exact edge-pair Fourier reduction and an obstruction to first-level closure

For a graph on Q8, its edge-indicator second moment averaged over
cube automorphisms has just 15 scalar parameters: parallel edges
at distance t (0 through 7), and distinct orientations with distance
t outside their two directions (0 through 6). Write them P_t and O_t.
Distance here is the number of differing fixed coordinates. This
note gives an exact PSD test for that particular 1024-by-1024 moment,
then a rationally checked **feasible pseudo-profile at 683 edges**
for an explicitly defined relaxation. This is not a graph or a
feasible point of all known semidefinite/flag constraints.

The direction-i edge set is a translation quotient on the seven
fixed coordinates. Its normalized Fourier character of weight w
exists exactly when the character does not use direction i.
In a fixed translation character there are 8−w available directions.
Equal-direction matrix entries give diagonal

    D_w = Σ_t P_t K_t(w;7),

where K_t(w;k) is the coefficient of z^t in
(1−z)^w (1+z)^(k−w). For distinct directions i,j both outside
the character, among the direction-j edges at any fixed common
six-coordinate position, the i bit has two choices and the character
is constant on them. The off-diagonal is therefore

    L_w = 2 Σ_t O_t K_t(w;6).

There is no off-diagonal when w=7. The scalar inequalities are
D_w−L_w ≥ 0 and D_w+(7−w)L_w ≥ 0 when w<7, and D_7 ≥ 0.
For a fixed m-edge graph the all-ones eigenvalue is exactly
mP_0 and P_0=m/1024, since a row's entries sum to m times
that edge's inclusion probability. These conditions follow
by exact orthogonal change of basis, not asymptotic approximation.

## A limitation of these constraints

INTEGER-MOMENT.json is an integer profile satisfying this PSD system,
pair-count marginal bounds, and the exact counts of all 92 possible
C4-free Q3 feature types: size, the four pair categories visible
in Q3, empty and opposite squares, and full three-stars. Here
“exact counts” means integer multiplicities of legal types with
the indicated marginals, not a realisable arrangement of all
1,792 Q3 faces. It additionally has the two degree-{5,6} aggregate
equations (3,420 three-stars and 2,990 adjacent retained pairs),
six empty squares, five opposite squares, and the 683-edge
normalization. Because each global square lies in six Q3 faces,
the last two counts must appear locally with multiplicity six.
Every row is checked in exact rational arithmetic by the standalone
standard-library verifier:

    python integer_moment_check.py

The integer profile rules out proving 682 from these necessary
conditions alone, even after adding the six-empty-square
requirement. Joint-gluing inequalities or higher moments are
needed on this route. The SciPy scout is only a discovery tool;
MILP status is not used as evidence. Independently, the literal
Fourier block tests check 1,160 integer columns and 30 rational
Boolean moments.

The translation-block direction was suggested in an interactive
Gemini Neon XHigh session using only public problem statements.
The factor of two, proof, exact pseudo-profile and checks here
are independently derived and verified. The paper of
[Zhou et al.](https://arxiv.org/abs/2611.27284v2) uses stronger
specific local distribution constraints; no limitation of their
finite certificate is claimed.
