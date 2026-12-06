# Dealer-free sparse-syndrome audit over passive private links

## Matched contract

One frozen input X_i per worker, X a vector over a finite field. Public
output is exact membership X in a fixed [n,r] evaluation code C=ker H,
where H has n-r linearly independent rows. The transcript plus joint
full local views of any fixed set B of <=f passive workers must have
identical distributions on valid X,X' agreeing on X_B. Invalid inputs
can be assigned by the source, but workers always run the fixed audit on
their frozen inputs. We only claim privacy among valid inputs. Links are
the same reliable authenticated ideal private edges as in the multipath
baseline; captured workers see incident messages, and there are no taps
on channels with uncaptured endpoints. No shared setup or distinguished
dealer. One execution, not mobile accumulation across executions without
erasure; fixed schedule and payload lengths. No hostile workers, active
VSS, fresh identity establishment, production or quantum network claim.

For each row j of H choose a fixed subgraph G_j of the allowed graph,
whose vertex set V_j contains the nonzero coefficient set A_j. Require
that for every permitted B, all unobserved vertices of A_j lie in one
connected component of G_j-B, unless fewer than two survive. Obstacles
outside the row support need not be connected. This can greatly shrink
the graph used by each individual syndrome coordinate.

## One private exchange, one public round

1. Each worker i samples independent uniform U_i. For each row j and
   each oriented edge {i,k} of G_j independently, its predefined
   source privately sends the other endpoint an independent uniform
   vector-mask m_{j,ik} (a field symbol per lane). Subtraction at one
   endpoint and addition at the other cancel exactly; in characteristic
   two the signs coincide. Different rows use independent masks even
   on the same link. No secret-dependent schedule or reuse.
2. All workers simultaneously publish Y_i=X_i+U_i. For each G_j
   vertex i, publish M_{j,i}=H_{j,i}U_i+signed incident masks.
   This includes Steiner vertices with zero coefficient.
   Set s_j=sum over V_j of M_{j,i}; by cancellation s=HU.
   Accept iff H Y=s. The public decision needs no extra private
   traffic or post-syndrome publication: it checks HX=0 exactly.

The two counts are private vector transmissions sum_j |E(G_j)| and
public vector values n+sum_j |V_j|. Per physical link all its masks
can be packed in one prescribed packet, with well-defined row labels.
One exchange means one synchronous round when authorized fixed-size
packets can carry all its per-link masks; no uniform bandwidth or
constant wall-clock claim.

## Full-transcript proof

Fix B. Condition on U_B and on every incident mask at B, all sampled
independent of X. For row j subtract incident-mask contributions
already known and restrict to G_j-B. The remaining independent edge
masks, through this graph's incidence map, are uniform on the space
of vectors with sum zero within each connected component. Every edge
column has this property, and a spanning tree realizes any admissible
zero-sum vector by filling a leaf's demand and repeating. Uniform
independent coins therefore induce uniform affine fibers in each row.

Every component other than the one containing the unobserved support
has zero aggregate unmasked addend. The remaining component's sum is
s_j minus the known captured contributions (if no support survives,
all unknown component sums are zero). So the complete row-specific
view, including issued public masked values, incident mask copies,
the captured participants' own coins, and arbitrary inactive
components, can be sampled using only s_j and U_B. For honest
vertices the view is exactly the uniform affine incidence fiber
associated with those component sums. Masks independent across rows
make their complete joint view independent of all other data about U
once U_B and s=HU are fixed. Correlations among H_j U values across
rows do not alter this conditional argument.

The posterior U given (U_B,s,masking view) is thus uniform on its
affine fiber. Its hidden difference space is the set of codewords
vanishing on B. For valid X,X' agreeing on B, X-X' is in precisely
that space. Therefore publishing Y=X+U preserves the conditional
joint law, including the captures' original X_B, and all observable
data. This is an exact statistical simulator, not an appeal to a
cryptographic assumption. For invalid X, the public record gives
HX=H Y-s, so we do not promise that all rejected inputs are
indistinguishable. Byzantine changes to any masked term can break
correctness, outside this honest-execution passive contract.

## Two explicit 64-worker fixtures

Each 32-byte vector contains 32 parallel independent GF(256) lanes
using x^8+x^4+x^3+x+1; canonical locators are field encodings 0..63.
The code consists of degree <=11 evaluations. Row supports have
size 13, with H_{j,i}=1/product_{k in A_j, k!=i}(x_i-x_k) on
the support and zero elsewhere. This is the degree-12 Lagrange
leading coefficient functional on 13 points, hence it vanishes
on every permitted codeword. The included literal shape A_0,G_0
is rotated in worker-label arithmetic modulo 64 for every j=0..51.
GF(256) arithmetic is used for coefficients and field evaluations,
not for the physical graph translations. The checker verifies H has
rank 52 for both fixtures without assuming field-locator symmetry.
Thus its kernel is the same canonical [64,12] RS code.

* Same physical graph as incumbent: displacements +/-1,+/-9,32,
  160 links. One base row uses 60 private edges and 35 broadcast
  vertices. Independently exhaust all 59,536 size<=4 subsets of
  base-row vertices and check that all remaining terminals connect.
  Outside-base captures are irrelevant to its row; rotations extend
  the check to every row. Private payload is 99,840 B; public is
  60,288 B; total is 160,128 B. Matched separate five-dealer path
  baseline is 204,960 private +2,048 public =207,008 B. Total savings
  46,880 B, about 22.65%, with unchanged topology and code.
* Alternative physical graph with displacements +/-1,+/-18,32,
  likewise 160 links but different topology. One base row uses
  53 private edges and 29 broadcasters. Exact 27,841 subset
  checks. Private 88,192 B, public 50,304 B, total 138,496 B.
  Against the previous best 160-link fixture the total savings are
  68,512 B, about 33.10%. Not a general graph- or traffic-optimum claim.

These are field payloads under one public board (one copy per
publicly posted vector). Frames, setup, acknowledgments, repeated
transport to several recipients, routing/control metadata and
physical broadcast fanout are not counted. The new scheme trades
more public bytes and local randomness for lower total and much
lower private hop-byte cost. Each independent random vector has
32 bytes: same topology consumes 64+60*52=3,184 vector draws,
alternative 64+53*52=2,820, versus 1,220 in the matched independent
five-dealer 5-path construction (60 polynomial coefficients and 4
random split vectors for each of 5*58 nonneighbor deliveries).
There is no claim of CPU or throughput improvement beyond the
symbol counts and ideal synchronous message rounds.

## Prior primary techniques and replay

* Meadows and Purdy, Summing over a Network without Revealing
  Summands, BIT 29 (1989), pp. 110–125, applies component-sum
  simulation to private graph aggregation. Bell et al., CCS 2020,
  https://eprint.iacr.org/2020/704 already use graph pairwise
  masks for secure aggregation. Neither primitive is claimed here.
  Our construction targets an audit of private RS input via
  sparse syndrome checks of independent masks, a directly checked
  support-specific graph family, and matched whole-audit accounting.
* Dolev–Dwork–Waarts–Yung, JACM 1993,
  https://research.google/pubs/perfectly-secure-message-transmission/
  is the classical secure message transmission antecedent for the
  separate-path baseline, with substantially stronger active results.
  Cramer–Damgård–Ishai, TCC 2005
  https://ir.cwi.nl/pub/16467 provides share conversion and
  pseudorandom secret sharing under previously distributed
  randomness and computational assumptions. Those are different
  setup and security regimes.
* FIPS 203 https://csrc.nist.gov/pubs/fips/203/final concerns
  computational key encapsulation, not graph-link topology or
  information-theoretic secure sum. HJKY and modern active VSS
  perform different verification and qualification tasks. No
  new primitive, end-to-end proactive system or priority claim.

Python check.py checks both finite graph/rank certificates, all
monomial orthogonality and 45 exact full-joint-view translations
in a small F5 audit, including a disconnected residual graph
negative control. Python uses no external packages. Lean 4.27.0
SparseAudit.lean verifies only the byte arithmetic, both without
axioms; privacy, protocol correctness and graph claims are not
end-to-end formalized.
