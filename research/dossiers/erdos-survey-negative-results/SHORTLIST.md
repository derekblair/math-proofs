# [HP] Erdős track: shortlist (2026-12-05, ~16:30 PST)

## Method
- Source: teorth/erdosproblems database (problems.yaml; 563 problems still open, falsifiable, verifiable or decidable).
- Read-only fetch of all 615 problem pages (refs/pages). Parsed comment counts, proof claims and "currently working on" reactions (refs/parsed.json).
- Read forum threads for the candidates (refs/forum).
- Formal-conjectures statements checked (refs/fc).

## Sweep reality (honest)
- 490 problems already have Lean *solutions*.
- Two sites cover every problem systematically with AI:
  - erdosproblemaday.com ("waves" of AI working reports);
  - erdosproblems.ai, a Plasma wiki of claims.
- Many AI-assisted forum posts (GPT-6 Astra, Claude, Aletheia).
- Nearly every finite-object problem we checked has already had exact SAT or Kramer–Mesner searches:
  - 902: all Cayley tournaments of order 47–65 eliminated (zenodo); 48 ≤ f(4) ≤ 67.
  - 944: Dirac k=4, r=1 has Lean proofs (Kitamura, Chan); the r=2 Cayley cases are SAT-swept (veljjanoski).
  - 835: k=10 and k=12 are dead via S(4,5,15) and S(4,5,17) (which do not exist); k=16 is under Kramer–Mesner attack.
    - We rederived the equivalence: a (k+1)-colouring of J(2k,k) is a large set of S(k−1,k,2k). Not new.
  - 811: the all-cliques case was closed in Lean.
  - 217 (n=9) and 213 (n=8): 900+ CPU-hour lattice searches already done.
- Mismatches recorded only, NOT reported: formal-conjectures tags the main theorem "solved" while the site shows open for 289, 348, 655, 848, 906, 985, 1097, 1110, 1133, 1207.

## Shortlist (odds = chance we produce a verified, new, nontrivial result in this session)
| # | target | why attackable | sweep | odds |
|---|---|---|---|---|
| 85 | Is f(49) = 8 or ≤ 7? Equivalently, is there a C4-free graph on 49 vertices with min degree ≥ 7? f(48)=f(50)=8 (StijnC, Sep 2026, "f(49) is tough"). If none exists, f(49) < f(48): the first known non-monotonicity. | Our lemma forces rigid structure: Δ ≤ 8; a degree-8 vertex exists; N(v) = 4 matched pairs; 8 blocks of 5; \|N2\|=40; each N2 vertex has ≤1 neighbour per block; partner blocks are anticomplete. This makes it a small SAT problem (~680 vars). | low (one expert comment) | **25%** to decide f(49). It cannot settle #85 itself ("all large n"). |
| 835 | Remaining cases k=p−1 ≥ 16: S(15,16,32) existence, via derived S(4,5,21) and S(5,6,22). | clean design theory | medium | 2% |
| 902 | non-Cayley tournament with S4 on < 67 vertices | finite checker | high | 2% |
| 944 | (4,2)-graph (k=4, r=2) | finite checker | high (SAT sweeps) | 2% |
| 217 | 9-point crescent configuration | finite object | high | 1% |
| 23 | small-n exhaustive checks (5n vertices, n=2,3) | finite | low, but only verification value | 30% to verify n=2; ~0% new insight |
| 1159 | bounded blocking sets in PG(2,p) | clean argument? | low | 1% |
| 628 | double-critical census at order 13, k=6,7 | finite | in progress elsewhere (erdosproblemaday) | 3% |
| 149 | Δ=4 graph with strong chromatic index 21 | finite | medium | <1% |
| 167 | Tuza small counterexample | finite | high | <0.5% |

## Plan
- Attack #85 / f(49) by exact SAT using the structure lemma, with two encodings (structured and generic) and validation on the analogous small cases d=3 (n=9) and d=5 (n=25).
- Secondary: #23 n=2 verification only if cheap, and not claimed as new.
