# Polynomial-space directed TSP with a structured core

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean proof map](../../lean/docs/atsp-additive-core.md) · [Verification record](../../VERIFY-181.md) · [Original reports](../../research/reports/2026-11-29-additive-core-tsp/README.md)

The input has signed binary weights, arbitrary outside and crossing arcs, and a supplied min-plus factorization on the core. The paper presents an exact optimization argument using port links, assignments and a path-cover recursion. It also describes the bounded-depth overlay variant and when a hidden core can be recovered.

**Formal status is partial.** Lean proves exact optimum costs for every core size. The main and overlay schedules take variable-length signed bit strings. Every stored program, the signed matcher included, is an executable Lean definition generated from one set of gate constructions for given label and port orders. Time and peak storage use these programs and assigned costs for mask and control operations. The recognition search also runs as an explicit command of a Boolean cell machine, within a linear factor of its charges. One cell command also decodes the binary depth and budget and passes the found mask through the detector and the interface circuit to the ports of the optimization schedule. Another runs the midpoint evaluator of that schedule at every depth, from a packed price table. A third chooses between that schedule and the one-path fallback after the search and runs the fallback, with the rest of the optimization schedule as a hypothesis. The five exponential estimates apply to that schedule up to polynomial factors. Lean also proves the one-sided typed recognizer without a supplied core, types or tables, its call bounds and its composition with one optimization, and the leading estimate of the three more restrictive tables with their pre-overhead bases at 90% core and the after-slack bases $1.85/1.875/1.995$ for the leading sum times the profile count and the recursion overhead. For a fixed type map the rectangle and triangle tests of the typed recognizer are a generated Boolean program with a polynomial gate count, and the deletion search runs with it on the cell machine within a linear factor of its charges. For an unknown type map the agreement test of one guess is a generated Boolean program as well, and the deletion search with it runs once per guess inside one enumeration level per component of the guess, on the same cell machine: for at least one label and one type it takes at most $(n+1)^{2a+2}$ times the steps of one guess's search plus one overhead per level, with the code of one search plus a linear term per level and the storage of one search plus one pending cell per guess cell. It fails exactly when the abstract search over guesses fails and otherwise returns a typed core within the budget; beyond $2a$ target labels it decides the recognizer exactly. The enumeration of small targets runs on the same machine: a candidate names $k$ positions and one type per position, a generated Boolean program computes its set, its type wires, the distinctness of its positions and the cleanness of its set for its same-type relation, and one enumeration level per position and per type nests these programs around the innermost body. For at most $2a$ target labels it decides the recognizer exactly, within $(n+1)^k(a+1)^k$ times the steps of one candidate plus one overhead per position, with the code of one candidate plus a linear term per position and the storage of one candidate plus one pending cell per candidate cell. Uniform program construction and control, the full bit-time and polynomial-space bounds, the composition of the typed recognizers with the optimization on cells, the separate coloring algorithm and the restricted cover/matching/transport/color specializations remain open in Lean. The construction of a program is charged from its blueprint: a cell command fixed by the instruction bound and two widths writes the dense code of the program, one block per bit of its image within the wider of two block bounds and no other cell, the time is at most the fifth power of the largest dimension plus two, a written code store determines the program, and the candidate test, the fixed-map engine, the walk oracle, the detector, the interface circuit, the matcher and the guard are constructed within the time of their gate bounds; producing the blueprints from the dimensions is not charged.

## Reproduction

Use Tectonic 0.17.0 and the cached bundle with Latin Modern. Run the following in this directory.

```sh
SOURCE_DATE_EPOCH=1797379200 tectonic --only-cached --untrusted paper.tex
```

## Citation

```bibtex
@misc{atspAdditiveCore2026,
  title = {Polynomial-space directed {TSP} with a structured core},
  year = {2026},
  month = dec,
  note = {Preprint with partial Lean formalization, 17 December 2026},
  url = {https://github.com/derekblair/math-proofs/tree/research/atsp-additive-core/preprints/atsp-additive-core}
}
```
