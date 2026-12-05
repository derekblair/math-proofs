# The deficient thirteen-correction half-XOR mode is excluded at the one-pair cap

At half-distance 160 in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), the rank-six nine-site **half-XOR mode** with at most one collapsed pair is now excluded. This uses the earlier local scalar restrictions and an exact signed-shape replay over each permissible local count, 8, 10 or 12. The corresponding zero-XOR mode, the full-rank short sides and the endpoint itself remain open. None of this establishes a new overall bound or Lean proof.

## Final half-XOR row

The completed direct bank has 249 zero runs and 31 nonterminal runs. The signed affine audit gives 2, 5 and 8 shapes at the three local counts, and had covered 14 of 15 shapes for both occupied-pair counts before the latest partition. The final shape has count 12, centered weight 78, extra sites 3 and 12, and both extra coefficients negative.

For zero occupied paired positions, partition the exact search by the projected multiplicities (0,1,2) at the first two ordinary sites in the solver's canonical order. For one occupied paired position, partition by its unique site: there are 25 centered-zero quotient sites. The exact audit checks all nine prefixes and all 25 sites, with no missing or live shard. The zero-occupied run rejects 105,672 mean candidates at total pair count zero and 14,400 at total pair count one. The one-occupied run rejects another 17,152 mean candidates at total pair count one. These are search counts, not inequivalent configurations. This covers all 15 registered signed classes at both occupancy cases.

## Zero-XOR flag transport

In zero-XOR mode the additional phase flag is affine on the deficient hyperplane. To identify signed shapes with a flag, refine each relation column color by the flag at that labeled spectral site. Group the columns using each invertible map on the two-dimensional relation space, keep the transformed sign syndrome, and verify the actual affine map and character multiplier on all nine sites. Those sites span the hyperplane, so their flag values determine the entire affine function. A sign multiplier toggles the reconstructed phase bit and the second digit of the negative count together: if the count n is replaced by k−n, the difference of second digits is k/2−n modulo two, equal to one in this mode. Thus it does not change the flag except for transport of the argument.

This compresses 107 zero-XOR scalar entries to 1, 5 and 6 signed flag classes for counts 8, 10 and 12. The direct runs cover both occupancy cases in 8 of 12 classes, leaving one occupancy each at (8,72), (10,72) and (12,84), and both at (12,72). Those cases have been split separately. The archived cutoff does not treat a partial prefix bank as an exclusion.

Unpack the terminal archive next to the two orbit audits and the shard audit. The raw terminal outputs and exact registration manifests are included. The shard patch takes the prior published C++ source and a destination source path.
