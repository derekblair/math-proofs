# RH5: a relative-onset control with an optimal gap-only shortcut bound

Dec 8 2026. Design and exact arithmetic only. This complements #389, whose fixed unscaled separation cannot test relative timing: scale alone recovers the unsigned gap. No rendered audio, model or human performance, novelty, or formal proof claim.

## Matched design

Within each source pair, draw independent uniform i,j from {0,1,2,3}; draw the label swap independently. At each scale s in {1/2,1,2}, put the earlier event at s(900+400i) ms, later at s(3500+C+400j) ms, with scale multiplying onset and duration. Choose C=0 or C=200 as a design grid; hold out the second grid at each scale using disjoint **source pairs** across splits. Use constant 13 s output duration and sources at most 900 ms unscaled; the clean gap between source intervals is at least 250 ms, leading pad at least 450 ms, trailing pad at least 1,400 ms before any mixing. Scaling protocol must preserve timing and separately control pitch/color. We count 192 cells across both grids and 96 within each, not 192 independent source items.

Success for a scalar time uses a closed ±40 ms band; joint localization requires both named onsets inside their own bands. Within each scale/grid, distinct values of either chronological onset, named onset, or gap have disjoint bands. Across the two grids **at the same scale** the gap bands are also disjoint (the closest centers are 100 ms apart). This is not global cross-scale disjointness. Treat grid, scale and source identity as known to all nulls; where labeled order is supplied, say so. In a practical split keep all render variants of each source pair together; use matched filler/noise and assess artifact-only strata before treating a gap estimate as perceptual evidence.

## Exact nulls and the trade-off

For a given scale/grid, let X and Y be the two chronological onset supports, both uniform and independent of size m=4, with all X before all Y. Give the order oracle unless specified.

- No timing cue: unsigned gap accuracy **1/4**, joint named localization **1/16**. Gap multiplicity on identical equally spaced grids is triangular; at the middle difference it is four. If order is withheld, a single named onset is **1/8** and both named onsets **1/32**, since the two supports are disjoint and order is independently fair.
- Exactly one onset known: unsigned gap accuracy **1/4** and joint localization **1/4**. The unknown onset remains independent uniform; this is why scores based on a single good timestamp do not establish relative grounding.
- Exact gap known but no onset cues: joint localization **7/16**. Given each gap, one joint answer can hit at most one compatible pair. Its optimum is the number of distinct gaps divided by m², reached by selecting one pair per gap. Knowing the gap plus either onset instead allows **100%** joint localization; do not multiply these ceilings.

In fact 7/16 is the **lowest possible** gap-only joint success among uniform independent 4×4 onset grids with disjoint per-onset tolerance bands, when the oracle sees the exact numeric gap. For arbitrary sorted m-point supports, the ordered list y_min−x_max,…,y_min−x_min,y_next−x_min,…,y_max−x_min has 2m−1 strictly increasing entries. The evenly spaced equal-step construction attains this lower bound. Unrelated grids with unique differences leak the entire pair to a gap oracle, despite reducing a model's blind gap success. This is the basic integer sumset bound adapted to a diagnostic, not a claim of a new combinatorial theorem.

## Reproducibility and limitations

Run `node research/dossiers/rh5-relative-gap-control/verify.mjs`. Integer arithmetic computes exactly optimal categorical decisions under each stipulated information set, checks separation/clip bounds for all 192 cells and checks the difference-set bound on 2,891 equal-cardinality grids from a 7-point alphabet. The projected nulls do not bound a model with unmodeled information such as render transients, background/filler boundaries or source-specific cues. A gap-oracle control is intentionally conservative, not an expectation for a blinded model. Stratify by scale and validate effective decoder timestamp quantization; ±40 ms is stricter than TEMPO's nominal 0.1 s tokens unless the evaluation adapts scoring.

Primary context, checked Dec 8: [original TAG task](https://arxiv.org/abs/2102.11474), [TAG-Bench](https://arxiv.org/abs/2609.01542), [TEMPO](https://kaousheik-26.github.io/tempo/), [AV-SyncBench](https://arxiv.org/abs/2607.00726) (isolated offset/jitter), and [DESED synthetic soundscapes](https://www.justinsalamon.com/uploads/4/3/9/4/4394963/turpault_sedseparation_icassp_2021.pdf) (synthetic event placement). Existing timestamp grounding, jitter and synthetic placement are prior art. No claim that the complete protocol is first; review and any later experiment are separate.
