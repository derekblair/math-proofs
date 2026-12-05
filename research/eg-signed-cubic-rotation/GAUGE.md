# Switching normalization of signed cubic rotation systems

Take the signed flags (dart d, bit b) with edge crossing
X(d,b)=(reverse(d),1 xor b xor t(edge(d))). The corner rule K follows the next
port if b=0 and the previous port if b=1, then toggles b.

For any vertex bit g, replace the local cyclic order with its inverse at each
vertex v with g(v)=1. Replace each edge twist t(uv) by t(uv) xor g(u) xor g(v).
The involution C(d,b)=(d,b xor g(tail(d))) intertwines old/new crossing and
old/new corner separately:
- Crossing adds g(v) after moving to v. Adding g(u) first and toggling the
  twist by g(u) xor g(v) produces the same result.
- Corner stays at its tail. Toggling b and reversing the port order together
  keep the same port; toggling the output bit and g commute.
Thus C maps old successor cycles bijectively to new cycles and maps each
crossing-induced reversal pair to a reversal pair. Therefore the physical
face count, multiset of lengths and numerical Euler characteristic agree.
The original graph is unchanged.

Choose a spanning tree and root it. Set g(root)=0 and propagate
g(v)=g(parent(v)) xor t(parent(v),v). This makes every tree twist zero, and
is the unique gauge with g(root)=0 doing so. Only the m-n+1 non-tree twist
bits need be retained when jointly enumerating local cyclic orders. For
cubic graphs, a simultaneous reversal at all vertices also preserves the
twists, and the same equivalence lets one fix the root port order (including
the singleton orientation choice for its labelled ports). This is a
switch-equivalent normalization, not a claim that the normalized port
orders are unchanged or a faster unrestricted genus algorithm.

The independent script checks 4,718,592 flag identities for the 8 local
switching generators over all 4,096 sign assignments of the cube, and
compares all 4,096 normalized face counts. It finds the predicted 32
tree-normalized sign patterns, each with 128 preimages in this fixed initial
local-order control. The switching statements above are written proofs;
the main signed theorem is verified separately.
