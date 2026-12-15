# The remaining small-image zero-norm cubic slit

Let F be an abelian group with injective doubling, let T be an additive
automorphism with T³ = I, and write N = T−I, Q = I+T+T², J = im(N).
Take marks a,b outside J with N(b−a) nonzero and Qa=Qb=0.

The companion Lean result handles |J|≥5 by constructing a simple C32.
Here is a written reduction and exact small-case replay for all |J|<5.
Together they give a simple cycle of length 8 or 32 in the same actual
one-bridge slit under the zero-norm hypotheses. The structural classification and embedding into the full small-image
case are written. Each of the six literal model cycles is separately
checked in ordinary Lean, including all edges, closure and simplicity.

If J has fewer than five elements, it is finite and has odd order:
negation pairs up all nonzero points, since doubling is injective.
Its nonzero element N(b−a) forces |J|=3. Put j=N(b−a). The restriction
of T to J is the identity: it has order dividing three but Aut(C3)
has order two. Thus N²=0. The norm now has Q=3I+3N=3I, as J has exponent
three. Consequently a,b,j are 3-torsion.

The T-invariant subgroup H spanned by a,b,j suffices. Its two
marked maps are restrictions of x ↦ Tx+a and x ↦ Tx+b; the identity
and the retained bridge are also literal restrictions. An actual cycle
there is a simple cycle in the original graph.

In H/J both marks are nonzero. If they are dependent they cannot be
equal, since then N(b−a)=0. So b=−a+δj, where δ∈F3, and Na=j because
N(b−a)=−2Na=Na. The independent basis a,j gives exactly the three
“line” cases in the script. If the quotient marks are independent,
a,b,j form an independent basis and Na=sj, Nb=(s+1)j for exactly
one s∈F3. These are the three “plane” cases. There are no presumed
restrictions on F beyond those stated.

The six finite graphs are built using precisely the OrderTwoSlit.Edge
generators of the companion Lean source: same-row identities and
both marked row matchings, plus only the bridge L0→R1, all undirected.
The deterministic search outputs literal simple C8s for the line cases
and C32s for the plane cases, testing adjacency and unique vertices.
Both nonzero-norm cubic marks and noncubic T remain outside this note.

    sha256sum -c SHA256SUMS
    python3 -B verify.py | diff - VERIFY.log

Also run bash replay_models.sh with Lean 4.27.0 and matched Mathlib. On a
repo checkout the sibling zero-norm-lean directory supplies the two small
shared graph modules. Pinned Mathlib: a3a10db0e9d66acbebf76c5e6a135066525ac900.
The script regenerates and checks the six ordinary-kernel witnesses.
