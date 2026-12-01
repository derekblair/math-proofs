# Exact Erdős #1160 comparison with odd cofactor nine

Let $g(n)$ denote the number of isomorphism types of groups of **exact** order $n$. For every integer $a\ge0$,

$$
g(9\cdot 2^a) < g(2^{a+4}).
$$

Here $2^{a+4}$ is the smallest power of two greater than $9\cdot 2^a$. This is a complete composite-cofactor family, not an arbitrary composite-cofactor statement, a cumulative comparison, or a solution of all of Erdős #1160.

## Proof map

* [Cyclic odd Sylow in the Fitting quotient](cyclic/proof.md): classify the cyclic branch into nonfaithful actions and actions with a primitive moving type of dimension six. The former inject into the already completed cofactor-three family and then into a disjoint split-(C_2) target reservoir. The latter use nonsplit good quadratic forms.
* [Elementary odd Sylow and the joint theorem](joint/proof.md): classify the elementary branch by the fifteen subgroups of a fixed semidihedral Sylow 2 subgroup of `GL₂(3)`. Exact fusion of the four moving types and a two-generator lift give bounds for a *jointly reserved* nonsplit target pool. The proof pays for the sum of the cyclic faithful and elementary populations, rather than adding two inequalities against the same whole target.
* For (a=0,\ldots,7), use the [published group catalogue](https://pi.math.cornell.edu/~kbrown/old/4340/number.pdf) and the [corrected order-1,024 count](https://gap-packages.github.io/smallgrp/doc/chap1.html). For the elementary branch (a=8,\ldots,50) is the exact signed/fibre-sensitive finite bridge, (a=51,\ldots,319) the exact conservative bridge, and (a\ge320) the analytic cover. The faithful cyclic branch has exact finite ranges (6\ldots22) and (23\ldots255), and analytic cover from 256 on.
* [All odd prime cofactors](../erdos1160-all-prime-cofactors/README.md), [cofactor three](../erdos1160-exact-near-dyadic-complete/README.md), and [cofactor five's variable-fibre receiver](../erdos1160-cofactor5-exact/bridge/proof.md) supply previously checked parts of the argument. The broader eventual dominance from [Li and Qiao](https://arxiv.org/html/2610.14509v3) is prior work; the result here is an exact all-exponent comparison for this particular family.

## Replay

Run `bash replay.sh` from this directory. The scripts recompute the exact bound counters and the outward rational envelope controls. In particular, the tiny-mass controller regenerates the 15-subgroup signature census and independently compares all 21 rows with the finite-controller fixture as parsed JSON objects. Textual key order is not part of that check. The two elementary finite bridges give minimum outward slacks of 1 and 895 bits respectively. The available evidence is the mathematical proof, pinned dependencies, and cold exact computations. The full comparison has **not** been formalized in Lean, and there is no global publication-priority claim.
