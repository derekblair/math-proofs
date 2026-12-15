# Five-state Smith parity and the high-girth one-defect barrier

**Written reductions for the pointed claw-free Sheehan problem, not a solution.** Begin with the cubic ring-and-three-stars root and a fixed planted rim edge e. All cycles below are undirected simple root cycles containing e. This extends the three-choice suppression in `SmithCompression.md`, using the cubic Hamilton parity theorem plus more choices at each star.

## 1. Two parity laws from five local modes

At each center choose one of five operations: remove all three spokes and discard the isolated center (mode O); remove just spoke j and suppress the degree-two center (the three modes T_j); or retain all three spokes and the center (mode F). Suppress every degree-two foot. If at least one center has a non-O mode, the result is a connected cubic loopless multigraph. Its remaining feet lie in the cyclic rim order, and each center kept by F is attached to that rim. The original edge e belongs to a unique compressed rim edge. By Smith/Thomason, the number of Hamilton cycles through it is even. If all modes are O, count only the planted root rim, which gives parity 1.

A root cycle is compatible if it uses no removed spoke and visits every nonsuppressed vertex. Each compatible cycle corresponds to one compressed Hamilton cycle (with the stated all-O convention). At the star of a given label, the allowed modes are precisely:

| Root-cycle status | Compatible modes |
|---|---|
| center inactive, all feet visited | O and all T_j |
| center inactive, unique foot j omitted | O and T_j |
| center inactive, at least two feet omitted | O |
| center active, all feet visited, spoke j unused | T_j and F |
| center active, foot j omitted | T_j |

An active center uses two spokes, so it cannot omit two feet.

**Exact fully visited active-set parity.** Fix an arbitrary set U of labels. Require F at labels in U, and sum modulo two over the four options {T_0,T_1,T_2,F} at every other label. All signatures are cubic, so the sum of their marked Hamilton counts is zero. Outside U a fully visited active center has two options and cancels. Other allowable statuses have odd multiplicity, except an inactive center omitting ≥2 feet, which is impossible there. It follows that the number of cycles that omit at most one foot per center and whose set of *active centers with all three feet visited is exactly U* is even. This is an exact-set refinement, not just an assertion about the total.

**Extreme-cycle parity.** For an arbitrary subset B, force O outside B, and sum over all five options inside B. The all-O signature is now the unique odd one, so the sum is 1. Inside B, the statuses surviving modulo two are precisely an active center omitting one foot and an inactive center omitting ≥2 feet. Thus there are oddly many pointed cycles avoiding all centers outside B and satisfying those extreme conditions inside B. For B nonempty none is the planted rim. This law does not guarantee domination.

## 2. Interpreting the defects

In the even-parity class let a be the number of active centers, t the number of omitted feet, a₀ the number of fully visited active centers, b the number of omitted feet at inactive centers, and r the number of rim edges with two omitted endpoints. Let c_r count cut rim edges with both feet visited. Each active center contributes two spoke endpoints adjacent to a rim cut, and each omitted foot contributes two cut incidences, giving |cuts|=a+t. Counting rim cuts by omitted endpoints gives |cuts|+r=2t+c_r. Since a−t=a₀−b, we get a₀+r=b+c_r. The total number of uncovered root edges is b+r, and the total chord count is a₀+c_r=2a₀−b+r.

In particular, at U=∅ the parity law promises a nonplanted cycle, but **if its omitted feet are independent it must be an induced dominating alternate**: r=0 and a₀=0 imply b=c_r=0. Thus on a root with a unique induced dominating cycle, this otherwise attractive class necessarily has adjacent omissions when nonplanted (cf. the all-singleton family in `SingletonParityLift.md`). At |U|=1 and with independent omissions, a nondominating cycle is precisely a **one-defect cycle** in this class: b=1, c_r=0, exactly one uncovered spoke and one chord.

## 3. One-defect cycles need a large active core at high girth

Suppose the rim projection is all-singleton (so its underlying graph is simple), and a one-defect cycle of the preceding form exists. Let k=a−1 be the number of ordinary active labels: active centers omitting their own third foot. Label d is inactive and omits one foot; label z is active and fully visited. Every cut rim edge belongs to an isolated omitted-foot run, since omitted feet are independent and c_r=0. For each omitted foot label i, direct two dependency edges from i to the two neighbor-foot labels of its run. Each neighbor is a retained spoke endpoint at an active center. The ordinary labels have two incoming and two outgoing edges, d has two outgoing and no incoming, and z has two incoming and no outgoing.

Every dependency edge is a distinct underlying edge of the rim quotient. Thus the internal simple graph on the k ordinary labels has at least 2k−2 edges: its only outgoing capacity to the outside is the two incoming edges at z. The cases k=0 and k=1 would force one omitted label to send two edges to the only available active label, contradicting simplicity (loops also prohibited). If k≥2, a 2-degenerate simple graph has at most 2k−3 edges, by deleting vertices of degree ≤2 down to its last pair. The ordinary-label graph therefore has a nonempty subgraph of minimum degree three.

If the quotient girth is g, the subgraph inherits that girth bound. For g=2r+1, distinct nonbacktracking paths of length at most r from a root give at least 1+3(2^r−1) vertices. For g=2r, use the two ends of an edge, expanding without crossing that edge for r−1 steps on each side; collision would create a cycle of length at most 2r−1, so there are at least 2(2^r−1) vertices. These are lower bounds on k, not just on the full input. The low-girth bound a≥5 is sharp: the literal 21-foot fixture in the replay has five active centers, four ordinary labels forming K4, one unused spoke chord, and one uncovered spoke. It is not a Sheehan counterexample.

## Evidence and limits

`smith-five-modes.cjs` checks 18,907 base root cycles, both parity identities over 2,688 bins each across all 21 prescribed rim edges, and the sharp one-defect fixture. `SmithFiveModes.lean` verifies the finite mode filters, the defect arithmetic, the degree-deletion inequality, and the literal sharp fixture. The graph reductions and Smith applications are written rather than end-to-end Lean. Prior related mechanisms include [Fleischner’s bipartizing suppression](https://www.sciencedirect.com/science/article/pii/S0012365X01000760) and the classical cubic Hamilton parity used in [the second Hamilton cycle algorithm literature](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2020.27). No priority assertion or completed direct Google novelty check. The remaining problem is to force a chorded dominating member of a pointed class, e.g. by pairing bad cycles or repairing a defect without losing e.