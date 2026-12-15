# Adaptive and static bounds for ideal rotating shares

[Paper](../../preprints/ideal-refresh/paper.pdf) · [Source](../../preprints/ideal-refresh/paper.tex) · [Lean entry point](../MathProofs/IdealRefresh.lean) · [Verification](../../VERIFY-160.md) · [Original question](../../research/reports/2026-11-29-ideal-adaptive-refresh/README.md)

Import `MathProofs.IdealRefresh` and open `IdealRefresh`. The [main theorem](../MathProofs/IdealRefresh/Main.lean) is

```lean
theorem headline (r : ℕ) (c : Bool) :
    IsGreatest (achievable (r := r) (Adaptive c)) ((5/8 : ℚ)^r) ∧
    IsGreatest (achievable (r := r) (Static c)) ((1/2 : ℚ)^r)
```

The clock `c = true` enforces nondecreasing times across **all** copies. With `c = false` every interleaving is allowed. `IsGreatest` asserts both attainability and an upper bound. `one_copy` specializes to $r=1$, `gap` proves that the ratio is $(5/4)^r$, and `mixture_le` bounds independent finite mixtures with rational weights. For zero copies both success probabilities are one.

## Which outcomes count

[Model](../MathProofs/IdealRefresh/Model.lean) uses one `World` per choice of seven bits $(S,T,U,V,A,B,C)$. The target is the pair $(S,T)$. Every site returns a Boolean function of its two bits. The middle mask of the second coordinate is $B$ at both middle times. The following table gives the exact inputs in the two coordinate systems.

| Site | Time | Original input | After the coordinate change |
| --- | ---: | --- | --- |
| `start` | 0 | $(U\oplus S,A\oplus T)$ | $(R,D)$ |
| `left` | 1 | $(U,B)$ | $(X\oplus R,Y)$ |
| `right` | 2 | $(V\oplus S,B\oplus T)$ | $(X\oplus Q,Z)$ |
| `finish` | 3 | $(V,C)$ | $(Q,C)$ |

Here $X=S$, $Y=B$, $Z=Y\oplus T$, $R=U\oplus S$, $D=A\oplus T$ and $Q=V$. The equivalence `coordinates` identifies the raw worlds with `Grant × Core`, where `Grant` is $(R,Q,D,C)$ and `Core` is $((X,T),Y)$. The lemma `score_eq` decomposes correct counts into sixteen sums over eight worlds. The extra endpoint information is used only in the upper bounds.

## One copy

[Cells](../MathProofs/IdealRefresh/Cells.lean) counts worlds with a specified target and two specified reply bits. There are just two possible values of $Y$ for a fixed target. `decode_le` bounds any decoder by the sum of the four largest cell counts, one per message pair. The Boolean enumeration `tables_all` covers every function `Bool → Bool → Bool` by its four values. `row_bounds` reduces the following tests for all 256 pairs in the kernel.

* For each first answer, the branch bound is $0,2,2,3,4$ when that answer occupies $0,1,2,3,4$ entries. The two branch bounds sum to at most five. Each branch is allowed its own second table.
* When the two tables are fixed, the sum of the decoder bounds over the four pairs of flips $(R,Q)$ is at most sixteen. Some individual flip pairs permit five correct worlds. An upper bound of four for **every** pair would be false.

[Upper](../MathProofs/IdealRefresh/Upper.lean) proves these bounds apply to decision trees on the original inputs. With the endpoints known, a tree with at most one remaining middle view factors through a single table and decoder. If the right query comes first, swapping $Y$ and $Z$ preserves the target and the sum. This gives `adaptive_le` at most $16\cdot5=80$ correct worlds. For fixed tables `decodeFixed` reconstructs the output from both middle replies for each grant. There are four choices of $(D,C)$ per flip pair, giving `fixed_le` at most $4\cdot16=64$.

## Repetitions and strategies

[Product](../MathProofs/IdealRefresh/Product.lean) defines `Play` as an inductive predicate on final output functions. Its constructors are a constant vector guess or a query at one available site in one copy followed by either of two subtrees. The selected site is erased on **both** continuations. Each subtree may select a different copy, site, table and eventual joint guess. Early stopping is allowed. A single rule assignment binds the entire tree. For `Static` a family of tables indexed by both copy and site must be chosen before any replies, while even the order may depend on past answers.

The mass of a correct tuple is the product of the current local weights. `wins_eq` identifies the sum at unit weights with the count of entire output vectors equal to the vector of targets. In `value_step`, joining optimal local continuations bounds the sum of the two updated values by the previous value. `interleaved_le` uses this fact at the queried copy and leaves all other factors untouched. The argument needs neither a product decoder nor a fixed interleaving.

[Schedule](../MathProofs/IdealRefresh/Schedule.lean) builds the matching lower bound. `batch` implements one round of copy-local queries, and `repeat_schedule` realizes four rounds in global time order. [Attainment](../MathProofs/IdealRefresh/Attainment.lean) supplies the plans. The adaptive plan checks whether $U=R$ and $Y=0$ after learning $R$. In that branch the next answer gives $Z$ and the target is $(0,Z)$. Otherwise the two final replies identify $X$ and the plan guesses $(X,0)$. The static plan reads just first coordinates and guesses $(R\oplus U,0)$.

`adaptive_count` and `static_count` give exact joint counts $80^r$ and $64^r$. `success` divides by the number of raw tuples, $128^r$. The proofs do not use the original dossier's enumerator or its normalized Lean companion. The [receipt](../../VERIFY-160.md) gives a separate count on the raw model.

## Scope

The results require independent uniform copies, one-bit outputs and sites restricted to one local pair in one copy. Joint queries on raw inputs, additional observations and operational systems are outside this model. The other notes bundled with PR #160 concern different experiments. Their Fourier, readout, simulator and quantum results are separate from `headline`.
