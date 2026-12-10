# Problem 5.2 of Yan–Xie–Huang–Xu (arXiv:2612.06800): informal proof (2026-12-07)

**Problem 5.2.** Does every non-median K_{2,4}-free k-median graph contain a convex Q3^- or a convex K_{2,3}?

**Claim.** Yes. Let G be connected, μ a medico vertex, G not median, G K_{2,4}-free. Then G has a convex K_{2,3}
or a convex (induced) Q3^-.

Notation: ρ(x)=d(μ,x) ("layer"). Q3^- = {t; x1,x2,x3; y12,y13,y23}, edges t-xi, xi-yij, xj-yij (9 edges), induced.
It is *complete* if some vertex is adjacent to y12,y13,y23, otherwise *incomplete*.

## 0. Facts from medico (H&TP 2023; reproved in our P5.1 Lean file)
(F) G bipartite; adjacent vertices have |ρ(u)-ρ(v)|=1; d(u,v) ≡ ρ(u)+ρ(v) mod 2.
(M) "meet": for all u,v there is exactly one m with ρ(m)+d(m,u)=ρ(u), ρ(m)+d(m,v)=ρ(v), d(u,m)+d(m,v)=d(u,v)
    (the median of μ,u,v; trivial cases u=v / u=μ / v=μ included).
(P) same layer, distance 2 ⇒ exactly one common down-neighbour. (P') same layer ⇒ ≤1 common up-neighbour.
Usage pattern ("meet argument"): if d(u,v) is known and two distinct vertices both satisfy the three equalities, contradiction.

## 1. Lemma A (K_{2,3} are convex)
K_{2,3} with sides {a,b},{c1,c2,c3}. If ρ(a)=ρ(b), a,b have ≥3 common nbrs but ≤1 down (P) and ≤1 up (P'): impossible.
So ρ(a)=L-1, ρ(b)=L+1 (wlog), all ci in L. Each pair ci,cj (same layer) has ≤1 common down and ≤1 common up, hence
common nbrs exactly {a,b}. K_{2,4}-free ⇒ common nbrs of a,b are exactly {c1,c2,c3}. All other pairs adjacent. Convex.
So if G has a K_{2,3}, done. Assume from now on G is K_{2,3}-free.

## 2. L1: every incomplete induced Q3^- is convex (K_{2,3}-free + medico)
In G: d(xi,xj)=d(t,yij)=d(yij,yik)=2, d(xi,yjk)=3 (parity + non-adjacency). K_{2,3}-free ⇒ N(xi)∩N(xj)={t,yij},
N(t)∩N(yij)={xi,xj}. Put ρ(t)=0 (relative). Pair (xi,xj) same layer ⇒ (P) exactly one of t,yij below;
different layers ⇒ t,yij both at 0. Let k = #{i: ρ(xi)=-1}.
- k=3: y's at -2. Let d1,d2,d3 be the common downs (P) of (y12,y13),(y12,y23),(y13,y23).
  Meet(x1,y23) is at layer -3; d2 and d3 both qualify ⇒ d2=d3. Meet(x2,y13): d1,d3 ⇒ d1=d3. Then d1 completes. ✗
- k=2 (x1,x2 at -1, x3 at +1): y12 at -2, y13,y23 at 0. d := common down of (y13,y23) (∉S). f := common down of (d,x1).
  Meet(x1,y23) at layer -2: y12 and f qualify ⇒ f=y12 ⇒ d~y12 ⇒ d completes. ✗
- k=0 ("type A"): x's at +1, y's at +2.
  (a) y12,y13: other common nbr u must be up (+3); u≁y23 (incomplete); Meet(u,y23) at +1: x2 and x3 qualify. ✗
  (b) geodesic x1-a-b-y23: a at 0 ⇒ Meet(x1,y23) (layer 0) gives a=t ⇒ b∈{x2,x3} (else t,y23 have 3 common nbrs).
      a at +2, b at +3: a∉S (else violates (a)); b≁y12 (by (a)); Meet(b,y12) at +1: x1 and x2 qualify. ✗
      [Exclusion E1: the +3 middle vertex b cannot touch y12. If b~y12, then b ∈ N(y12)∩N(y23) and b ≠ x2
      (b is at +3, x2 at +1). By (a) applied to the pair (y12,y23) (type A is symmetric in 1,2,3),
      N(y12)∩N(y23) = {x2}. Contradiction.]
      a at +2, b at +1: b∈{x2,x3} ⇒ a=yij by (P'); else e:=common down of (b,x1); e qualifies for Meet(x1,y23) ⇒ e=t ⇒ K23. ✗
- k=1 ("type B"): x1 at -1; x2,x3 at +1; y12,y13 at 0; y23 at +2.
  (a1) y12,y13: extra common nbr u is up (+1); u≁y23; Meet(u,y23) at 0: y12,y13 qualify. ✗
  (a2) y12,y23: extra common nbr u (+1). e:=common down(u,x3); Meet(u,t) at -1 is x1 (t≁u by K23-free);
       f:=common down(e,t) qualifies ⇒ f=x1 ⇒ x1~e ⇒ e∈N(x1)∩N(x3)={t,y13}; e=y13 ⇒ u completes. ✗ (y13,y23 symmetric)
       [Exclusion E2: t≁u. K_{2,3}-freeness gives N(t)∩N(y12) = {x1,x2}. If t~u, then u ∈ N(t)∩N(y12) with
       u ≠ x2 (u is the extra common neighbour) and u ≠ x1 (u at +1, x1 at -1). Contradiction. Hence d(u,t)=2 and
       Meet(u,t) is at layer -1.]
  (b1) x1→y23 geodesic is strictly ascending x1-a-b-y23; b∈{x2,x3} fine; else e:=common down(b,x2), Meet(b,t)=x1,
       f:=common down(e,t)=x1 ⇒ e∈{t,y12} ⇒ contradiction (t≁b by K23; y12≁b by (a2)).
  (b2) x2→y13 geodesic x2-a-b-y13 (b3 symmetric):
       (i) a:0,b:-1: Meet(x2,y13)=x1 ⇒ b=x1 ⇒ a∈{t,y12}.
       (ii) a:0,b:+1: b=x3 ⇒ a=t; else a∉{t,y12} (K23 / (a1)); Meet(b,t)=x1; f:=common down(a,t)=x1 ⇒ a∈{t,y12}. ✗
       (iii) a:+2,b:+1: b=x3 ⇒ a=y23 (P'); else a≠y23 (by (a2)); e:=common down(b,x2); Meet(b,t)=x1;
             common down(e,t)=x1 ⇒ e∈{t,y12} ⇒ ✗ (t≁b; y12≁b by (a1)).
       [Exclusion E3, used in (ii) and (iii): t≁b. K_{2,3}-freeness gives N(t)∩N(y13) = {x1,x3}. If t~b, then
       b ∈ N(t)∩N(y13) with b ≠ x3 (the case hypothesis of the "else" branch) and b ≠ x1 (b at +1, x1 at -1).
       Contradiction. Hence d(b,t)=2 and Meet(b,t)=x1 applies.]
  Pairs t-yij, xi-xj: K23-free. Adjacent pairs trivial. Hence S convex.

## 3. L2: a K_{2,3}-free non-median graph with a medico vertex has an incomplete induced Q3^-
Assume every induced Q3^- is complete. Rerun §3 of the paper (Lemmas 3.1, 3.2, Props 3.3, 3.4) with
"Q3^--free" replaced by "every induced Q3^- is complete":
- Lemma 3.1 builds the induced Q3^- {x,y,z,b,c,p,q} with centre b and degree-2 vertices x,z,p (d(v,x)=d(v,z)=s,
  d(v,p)=s-2). A completing vertex u ~ x,z,p has d(v,u)=s-1 (adjacent to x and p), so (x,z,y,v) is good. ✗
- Lemma 3.2 builds {b,p,t,x,a,z,y} with centre a and degree-2 vertices b,x,z (d(v,b)=s-2, d(v,x)=d(v,z)=s);
  completing u has d(v,u)=s-1 ⇒ good. ✗
Hence (Props 3.3/3.4, starting from μ-meshedness) G is v-meshed (quadrangle condition) for every root v.
Then **Lemma M** (self-contained, replaces the paper's citations of Props 2.4/2.5):
G connected, bipartite, meshed at every root, K_{2,3}-free ⇒ every vertex is medico ⇒ G median.
- Existence of median(v,x,y): push down local maxima of an x-y geodesic using QC rooted at v; the valley bottom works.
- Uniqueness by induction on d(x,y): medians m1,m2; x1,x2 the first steps of x→m1, x→m2 (down). If x1=x2 induct.
  Else c := common down of (x1,x2) (QC at v). If d(c,y)=d(x,y)-2, median(v,c,y) is a median of (v,x1,y) and of
  (v,x2,y) ⇒ m1=m2 by induction. If d(c,y)=d(x,y): rooted at y, x1,x2 have common nbrs x,c one step farther, so QC
  at y gives e one step closer ⇒ x1,x2 have 3 common nbrs x,c,e ⇒ K_{2,3}. ✗
Contradiction with non-median, so an incomplete induced Q3^- exists; by L1 it is convex.

No CAT(0)/simple-connectivity/weak-modularity citation is needed; the only imported facts are the paper's
own §3 argument (re-checked) and the medico facts (F),(M),(P),(P') (re-proved in P52/Base.lean).

## Remarks on hypotheses
* Medico ⇒ bipartite, so any K_{2,4} (resp. K_{2,3}) subgraph is automatically induced; the Lean statement
  excludes only *induced* K_{2,4}, which is therefore the same hypothesis.
* Connectedness is assumed (k-median graphs are connected by definition). Finiteness is not used anywhere (the Lean proof has no `Fintype`/`Finite` assumption).
* "Median" = every triple has exactly one median (`IsMedian`), equivalently every vertex is medico.
* The Lean proof of L2 follows the paper's §3 route (Lemmas 3.1/3.2, Props 3.3/3.4) re-done from scratch
  (`P52/L2.lean`: `QC`, `prop33`, `QC_all`), then Lemma M (`P52/LM.lean`: `medEx`, `medUn`). No result of the paper
  is imported as an axiom; Props 2.4/2.5 of the paper (cited there from the literature) are not used.
