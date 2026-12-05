# Neon brief HP-1: peer brainstorm + critique (higher-profile open problems; cap sets)
Label the first line of every file you write: "Neon brainstorm/review (HP); not a proof; native review pending".
Write ONLY under /workspace/research/HIGHPROFILE/neon/ . Write findings INCREMENTALLY (the VM freezes).
Rules: read anything under /workspace/research/HIGHPROFILE; no Lean/lake builds; Python only with `nice -n 19`,
`ulimit -v 1500000`, `timeout 600`, one at a time; do not touch running jobs, other tmux sessions, git; no network
except reading public arXiv/abs pages if you need to check a claim; delete nothing. Original work only.

## Context
Dee wants higher-profile open problems. Shortlist + odds: /workspace/research/HIGHPROFILE/PLAN.md.
Top pick: cap sets in F_3^10 (record 2432 = 2*1216 from a PG(9,3) cap; Holden arXiv 2611.19543 (Nov 2026) got
r(9)>=1104 and r(11)>=5744 with a "reflection lift" R2; n=10 untouched). Our work: HIGHPROFILE/capset/ (hp_cap.py has
an independent exact cap checker and the lift; RESULTS.md has what we tried).
Findings so far (all exact, checked):
- R2 lift objective = choose C,A1..A4 in F3^m (caps) with 0 notin C+A_i+A_i, 0 notin A_i+A_j+A_k; size 8(|C|+sum|A_i|).
  m=5: Holden's 138 is a local optimum for our ILS. m=6: best 288 (from R2(Hill)=512-cap) -> 2304 < 2432.
- Doubling route: the 1104-cap leaves only 92 free directions; best PG(9,3) cap from it 1184 (needs >1216). Dead end:
  other directions have multiplicity >= 20 except 64 with multiplicity 2.
- Generalised carriers: lift L = U_f X_f x S_f with X_f in F3^K and rule "every line of F3^K with all labels present
  has label multiset {0,i,i} or {i,j,k} distinct nonzero". K=4: ILS max total 39-40 (Holden's E,F_i = 5x8).
  K=5 search running (need sum |X_f| T_f > 2432 with T=(40,25,25,24,24) from the 236-cap).

## Asks (each in its own file, in this order)
1. CRITIQUE_SHORTLIST.md: is the shortlist right? Which candidates are mis-rated, already solved in 2026, or missing
   (name concrete, checkable targets with sources)? Rank the top 3 for a 2-core box.
2. CAPSET_IDEAS.md: concrete constructions that could beat 2432 in F_3^10 (or 1104 in F_3^9, 5744 in F_3^11,
   236 in F_3^7, 512 in F_3^8). Prefer recursive/product/lift constructions with a parameter we can search
   (Edel–Bierbrauer product caps, extension of generalised product caps, caps from PG(9,3) with big automorphism
   groups, projective version of R2). For each: the exact condition to check, the size formula, and a quick feasibility
   estimate. Test any cheap ones yourself (light Python) and report numbers.
3. Then STOP and wait for claims to review in this session.

## Update 11:50 (overrides "Asks" order above; answer in these files)
Latest results table: /workspace/research/HIGHPROFILE/capset/RESULTS.md (all routes so far land at 2208-2336 < 2432).
We want REAL NEW IDEAS, not polish. Please cover, in CAPSET_IDEAS.md:
 (a) Symmetric / orbit-union caps in F_3^10 (and 11, 12): which prescribed automorphism groups G (cyclic Singer-type on
     PG(9,3) or GF(3^10)*, affine groups, subgroups of Aut of the Hill cap / Calderbank-Fishburn 236 / Holden 1104 / Edel
     1216-cap in PG(9,3)) make a Kramer–Mesner orbit-variable search (ILP/SAT/local search) small enough for a 2-core box
     and still large enough to contain a >2432 cap? Give concrete groups with orbit counts and why caps >2432 might be
     G-invariant (e.g. known record caps' automorphism groups).
 (b) A projective or other version of Holden's reflection lift (e.g. for PG(n,3) caps, or lifting with other involutions /
     order-3 or order-4 symmetries), with the exact compatibility condition and size formula.
 (c) Anything in the 2025-26 literature we missed on small-dimensional caps (Edel/Bierbrauer updates, new PG(9,3) caps,
     AI-search results). Say clearly if you are unsure whether a paper exists.
Then in CRITIQUE_SHORTLIST.md: sanity-check each probability in PLAN.md (too high / too low, why).
Keep it to about 45 minutes total. Then STOP.
