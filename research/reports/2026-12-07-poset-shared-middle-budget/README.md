# Shared middle-anchor budget for three marked elements
2026-12-07. Written reduction and exact regression replay. Not a solution of the 1/3–2/3 conjecture; no new Lean certificate, human peer review, or priority claim.

Fix a finite poset P of incomparability degree at most D and any feasible
three-mark order a<b<c. Let f(s)=binom(D+s,s) and
F(D)=f(floor(D/2)) f(ceil(D/2)). Then Pr(a<b<c) >= 1/F(D).

Use the directional shuffle inequality of [math-proofs #122](https://github.com/derekblair/math-proofs/pull/122), with its stable-sort groups A=↓x∩I(y), B=↑y∩I(x) (inclusive ↓,↑). Impose a<b and then b<c. Let Q be the closure after the first comparison. If a<b was already true assign the first middle-block A₁ the empty set; otherwise A₁=↓_P a∩I_P(b). If b<c holds in Q assign the second middle-block B₂ the empty set; otherwise B₂=↑_Q c∩I_Q(b). Both blocks are subsets of I_P(b). They are disjoint because every first-step blocker A₁ is below b in Q, while every second-step blocker B₂ remains incomparable with b in Q. Hence s+t≤D, where s=|A₁| and t=|B₂|. The opposing group in each step is at most D, including after closure since no incomparability is created. Multiplying the conditional bounds gives a denominator at most f(s)f(t). The ratio f(k+1)/f(k)=1+D/(k+1) decreases with k, so exchange until the two arguments differ by at most 1; monotonicity permits total D. This gives F(D). In the endpoint-incomparable case, if the first comparison is imposed then its opposing group excludes c, hence has size ≤D−1. One can therefore use max over s+t≤D of binom(D−1+s,s)binom(D+t,t), but F(D) will suffice below.

## Consequence for the ACPP bounded-degree margin
In [Aires–Chan–Pak–Panova v2](https://arxiv.org/html/2609.30888v2), §§2–4, put c0=(5−√5)/10, q3=1/F(D), η=q3/12, D≥4. In §3.2(iii) use q3 in lieu of their lower bound on the two feasible marked triple events. Their corrections R are bounded by (5+3√5)η<q3. Since F(D)≥F(4)=225, c0+η<2764/10000+1/2700<67/242, so Lemma 2.3 still excludes Case C (the other two cases reach 1/3). The two events are y<w<x and z<w<y (when feasible); each has probability at least q3 and at most R by (2.6), so neither occurs. The rest of Lemma 3.2 is structural. Lemma 4.1 has no threshold assumption; Lemma 4.2 uses Lemma 3.2 and a<1/3, preserved by the bound above.

In a nontrivial connected incomparability component, the first expected-height vertex v₁ is minimal because P-comparison forces strict expected-height comparison. There is another minimal z, because a unique minimum would be comparable with all elements and yield an isolated vertex. In imposing z<v₁, the shuffle's first group is a singleton; the second has size at most D. Thus Pr(z<v₁)≥1/(D+1), so M≥d₁≥1/(D+1) in §4.3. Lemma 4.2 gives delta≥c0+M/6>c0+η. Distinct incomparability components are ordinally arranged, so choosing any nontrivial component gives the result for P. For D≤6 the stronger known 1/3 bound follows from range ≤6 (cited by ACPP).

Thus for D≥4, delta(P)>c0+1/[12 F(D)]. Stirling gives F(D)=Theta((27/4)^D/D), versus the published denominator 12(D+1)^(3(D+1)). No revised global bound is claimed here.

## Overlap and reproducibility
The pair compression is prior repository work #122. The antichain order DP of
[#125](https://github.com/derekblair/math-proofs/pull/125) gives the individual
conditional factors, including the simpler 2/(C C') endpoint bound. The new
ingredient here is summing the two blocker sizes against the *same* degree
budget and using it specifically to sharpen ACPP. #126 is exact counting,
#184 already refutes adjacent maximizers, #262 supplies an enormous global
cutoff and explicitly substitutes the older ACPP rate, and #317 formalizes
a distinct fixed-exterior truncation. No strict priority claim.

Replay: `python3 replay.py`, standard library only. See `VERIFICATION.md`.
