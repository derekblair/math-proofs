# Exact rank obstruction for path disjointness cancellation

For each k≥1 form a simple connected cubic graph with two boundary
vertices v,w and k serial switches, with ten vertices per switch.
There are two named lanes P,Q. Within a switch, write lane entries
p,q and exits p',q'. Use shared route x–y, with edges
p–x,q–x,y–p',y–q'. The respective private routes are
p–a–b–p' and q–c–d–q'. Add a–c and b–d, used only to complete
degrees. Connect consecutive switches from p' to the next p and
from q' to the next q. Join v to the first p,q and the final p',q'
to w. Add edge vw. All vertices have degree three; the graph is
triangle-free and contains the square a–b–d–c–a, hence girth four.
The two named route families do not use the extra edges a–c, b–d,
or vw.

Every binary word s of length k gives one simple oriented P-lane
v–w path P_s: in switch i use the shared route iff s_i=1. Similarly
choose a Q-lane v–w path Q_t for every word t. Both lengths are
4k+1. The common graph of their interiors is precisely one disjoint
edge x–y per coordinate with s_i=t_i=1, and no other vertices or
edges. In particular the signed common-feature sum is exactly
x(s,t)=Σ_i s_i t_i, and the simple-cycle concatenation condition
is D(s,t)=1 iff x=0.

* A univariate polynomial in the common-component count which
  vanishes on every invalid pair and is nonzero at zero must have
  degree at least k over characteristic zero (the values 1 through
  k are all present in a single row, for s=all ones).
* On the k independent matched-component bits, the unique
  multilinear polynomial is ∏_i(1−s_i t_i), so all 2^k component
  subset monomials occur over every field. This is a statement
  about that component-indicator basis, not all possible encodings.
* As a matrix over any field, D is the k-fold Kronecker power of
  [[1,1],[1,0]], which is invertible in every characteristic.
  Therefore every separated dot-product identity
  D(s,t)=Σ_{j=1}^L A_j(s) B_j(t) needs L≥2^k, even if the
  coordinates are arbitrary signed functions, not overlap features.
  An explicit one-shot equality-key contraction has at least that
  many necessary distinct keys. This does not imply that every
  input emits exponentially many keys, an aggregate algorithm must
  materialize all these coordinates, or any time lower bound for
  cycle counting on adjacency-list inputs.

Uniformly subdividing edges by any integer factor d keeps maximum
degree three, multiplies girth and half lengths by d, and keeps
the same disjointness matrix. This gives the corresponding
rank lower bound 2^Ω(h/g) on a family with supplied growing girth.
The univariate condition requires characteristic zero or distinct
representatives of all counts; the matrix-rank argument does not.

Run python3 verify.py for exact standard-library controls at
k=1,…,7: cubic route lengths, simple paths, exact intersections,
and independent Gaussian elimination over F2. No Lean claim.
