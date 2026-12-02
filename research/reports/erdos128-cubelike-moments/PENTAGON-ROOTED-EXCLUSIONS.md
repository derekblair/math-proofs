# Pentagon-rooted sparse-half exclusions

This note gives necessary conditions for a triangle-free graphon with no fractional half of unordered edge cost at most a threshold (c). The result is a written reduction for Erdős #128, not a better general bound, a Lean proof, or a priority claim.

Let (e(a)=\frac12\int W(x,y)a(x)a(y)\,dx\,dy), and call (0\le a\le1) a fractional half when (\int a=1/2). In a putative counterexample the essential maximum degree is at most (1/2): almost every vertex has an independent positive-support neighborhood, which includes the support needed for a zero-edge half whenever its measure is at least (1/2). In particular, extending a selector by mass (b) increases its cost by at most (b/2); this follows by integrating the selected degree along the line segment from the old selector to the new one. Shrinking never increases cost.

## A two-sample constraint for arbitrary roots

For any rooted selector (a) of mass (s), adding mass or shrinking gives a half of cost at most
\[
e(a)+\tfrac12(\tfrac12-s)_+.
\]
For every (t>0), ( |z|\le z^2/(2t)+t/2), so the counterexample requires
\[
e(a)-c+\frac{1}{4}\Big(\tfrac12-s+\frac{(s-\tfrac12)^2}{2t}+\tfrac t2\Big)>0 .
\]
Two extensions represent the whole polynomial: use (\tfrac12 W(u,v)a(u)a(v)) for the first term and the product of two independently sampled centered selectors for the square. This leaves six root slots at order eight, or five roots and one sampled nonnegative profile filter. For the balanced pentagon, class weights ((1,0,1,0,1/2)) have mass (1/2) and cost (1/50); with (t=1/80) this row is (-299/80000) at (c=253/10000).

## A two-sample structural exclusion using an induced pentagon

Fix an ordered pentagon as roots. Let (x_i) be the mass of vertices whose root-neighbor mask is exactly ({i-1,i+1}), with indices modulo 5. Put (g=\sum_i x_i), (\delta=1-g), (V=\sum_i(x_i-g/5)^2). Vertices in the same class or nonconsecutive classes share a root neighbor, so no such pair can be adjacent. The union (A) of the five classes is therefore a subgraph of the complete weighted pentagon on those classes. For a non-binary graphon, assign root adjacency using independent auxiliary coordinates per outside sample, lift (W) without changing its values, and apply the same argument on that lifted space. Almost-everywhere triangle-freeness gives the shared-neighbor exclusion. The cost of a selector on the lifted space equals that of its conditional mean on the original space.

For (g\ge 1/2), apply [Razborov's Theorem 1.2](https://www.mathnet.ru/php/archive.phtml?jrnid=sm&option_lang=eng&paperid=9615&wshow=paper) to the complete weighted pentagon. A complete pentagon blow-up has no induced (2K_2): an induced matching would need four distinct classes, whereas the four classes induce a path; a repeated class creates an additional cross edge. The weighted statement follows by rational blow-ups then compactness of the five class weights. There is a selector of mass (g/2) supported on (A) with cost at most (g^2/50) even before removing any edges. Enlarge it within (A) by mass (\delta/2). In the complete weighted pentagon the maximum degree is (M=\max_i(x_{i-1}+x_{i+1})). This gives a half of cost at most (g^2/50+\delta M/2).

By Cauchy–Schwarz, (M\le2g/5+\sqrt{6V/5}): the centered indicator of a pair of coordinates in dimension five has squared norm (6/5). Applying (2uv\le u^2+v^2) bounds the half cost by
\[
U_t= \frac{g^2}{50}+\frac{\delta g}{5}+\frac{3V}{10t}+\frac{t\delta^2}{4}.
\]
On (0\le g\le1/2), the three terms independent of (V) are concave for (1/8\le t\le1/2); their endpoint values are (t/4\ge1/32) and (1/200+1/20+t/16). Thus (U_t-c>0) there too, for any (c<1/32). Consequently the polynomial (U_t-c) is positive at every feasible rooted pentagon of a counterexample to a target below (1/32).

An order-seven exact representation samples two independent vertices. The indicator of both being in good classes represents (g^2); the indicator of exactly one being good represents (2g\delta); a same-good-class pair represents (V+g^2/5); and the indicator of neither being good represents (\delta^2). Multiplying by a nonnegative one-vertex profile filter lifts the polynomial to order eight. This uses the published induced-matching theorem as a dependency, not as a novelty claim.

## Checks and scope

Integer tables for the two-sample Lipschitz constraints and the structural constraints were checked by distinct labeled-permutation replays, twelve cases each, (483{,}840) permutations per family. The structural constraints exclude the three saved numerical candidates from earlier order-eight relaxations (best normalized row values about (-0.00235,-0.00263,-0.00259)). These candidates were **not actual graphs, and not feasible for every PSD constraint**. This is evidence that the new rows distinguish important old search states, not a certificate of infeasibility for the new program. The previous unconstrained-density search put most of its mass near the balanced-pentagon flag distribution. No usable general dual certificate was found in the bounded runs.
