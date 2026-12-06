# A fixed 8-flow need not lift through a prescribed circuit

In the [July 2026 unrestricted cycle double cover proof](https://cdn.openai.com/pdf/04d1d1e4-bc75-476a-97cf-49055cd98d31/cdc_proof.pdf), a fixed nowhere-zero flow in `F₂³` assigns edge differences. Consistent two-element edge labels yield a double cover. A prescribed circuit is a component of one label class exactly when its two edges meeting at each vertex share one common label all around the circuit. The unrestricted result does not require this.

**Exact obstruction.** On the simple graph `K₃,₃` with parts `{0,4,5}` and `{1,2,3}`, prescribe the circuit `2–4–3–5–2`. Its edge complement is a tree. In the order written the circuit flow labels are `1,2,3,4`, where integers are three binary bits. On tree edges `01,02,03,14,15` they are `4,5,1,3,7`. This is nowhere-zero and the XOR of the three values at each vertex is zero. Yet no compatible two-element edge labels with these differences retain the circuit. Lean checks the two-edge contradiction and flow data. The same graph and circuit admit a lift from other flows. This is an obstruction to fixing the flow before prescribing the circuit, **not** a counterexample to the prescribed cycle double cover conjecture.

## Exact pinning rule for a fixed flow

With local edge order `a,b,c` and the same notation for edge IDs, the three pairs are
`{t,t+f(a)}`, `{t+f(a),t+f(c)}`, and `{t,t+f(c)}`.
Every valid triple with the fixed distinct nonzero differences has this form: `t` is the unique intersection of pairs `a,c`; their other endpoints are then forced, and parity forces the last pair. At a prescribed circuit vertex put its circuit edges first and last, and pin `t` to a shared unknown `s_i` for the entire circuit. Each circuit edge has pair `{s_i,s_i+f(e)}`, so those edges are already glued. Only the remaining edge equations need solving. For an edge `uv`, if `g_{v,b}=f(a)` and the other two local offsets are zero, the equation is
`t_u+t_v+ε_e f(e)=g_{u,e}+g_{v,e}`.
The two translations may coincide as variables for different leaves of one prescribed circuit. One may eliminate the edge scalar by applying the annihilator of `f(e)` to both sides. This reasoning applies with any number of vertex-disjoint prescribed circuits.

At each circuit vertex the preceding circuit edge is listed first. The local order is `(1,2,3)` at vertex 0. Writing `s` for the prescribed label, edges `02,03` require
`t₀+s+ε₀₂·5=4+4=0` and `t₀+s+ε₀₃·1=2`.
The second binary coordinate simultaneously has to be zero and one.

## Census and replay

The four circuit edge values uniquely extend to the complementary tree by xor-ing leaf demands across each tree cut. Enumerating all four-tuples of nonzero circuit values gives 1,092 nowhere-zero flows, 420 admitting the prescribed lift and 672 not. The replay independently enumerates literal two-label edge sets and checks the same outcome on all 1,092 flows; it also prints an explicit positive witness. Use `python3 replay.py` and Lean 4.27 with Mathlib for `FixedFlowK33.lean`. The local contradiction and graph-flow data are kernel checked; the full flow census is independently reproducible Python, not a kernel claim.

The relevant broader baseline is [Hušek and Šámal, *Exponentially Many Circuit Double Covers*](https://arxiv.org/abs/2607.24724), in particular their distinct fixed-flow criterion for five allowed labels, and [Hoffmann-Ostenhof, Zhang and Zhang on prescribed non-separating cycles](https://arxiv.org/abs/1711.10614). This packet does not claim priority for the general pinning idea or advancement of the unrestricted theorem.
