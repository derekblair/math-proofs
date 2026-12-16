# Rebuilding the uniform certificates

The [Lean sources](../../../../lean/MathProofs/TomarPencil/) contain the data and their proofs. These generators are optional. They use Python 3.10 or newer with NumPy and assertions enabled. Run from this directory.

```sh
python3 -B generate.py --check
```

The check generates 79 modules in a temporary directory, compares each with its tracked counterpart and reports any mismatches. To inspect a separate set, use `--output` with a new directory name instead. No generator invokes Lean or reads the counts from the independent uniform computation.

## The local support test

[signs.py](signs.py) represents a positive sign by an unset bit. In the local plane the four forms are ordered as vertical, horizontal, sum and difference. For each site the equations use two variables. At the three sites with first coordinate zero the variables describe side lines. Six other sites describe array rows.

Subtract the reading at parameter zero on each line from the other two to obtain 24 equations. The matrices in `arrays` give the coefficients of the site variables, slopes and offsets. Row reduction supplies linear combinations eliminating the sites. For each setting of the twelve slopes, evaluate these combinations, then group settings with identical values. If a group misses a required pair of values at a site, it cannot support every request. A single form suffices if one of its three values is missing. The Lean checker uses two bit planes to evaluate the combinations and reruns the missing-value tests.

[local_tests.py](local_tests.py) emits the 182 representative exclusions. In the descent table, zero leaves a word for the join and one indicates a rejected representative. Each larger entry encodes a step count and a generator. The checker proves that the image has strictly smaller positive depth. Coverage follows by induction.

[cycles.py](cycles.py) joins the remaining 793 words along the three vertical anchors. A nine-bit row gives the three signs in each of three cells after normalizing the first reading. Both directions of each adjacency are checked. A closed walk specifies the three rows of a table. The leaf supplies a failing frame or points to the final 181 arrays.

[offsets.py](offsets.py) finds incompatible linear conditions for five representatives of the arrays with a negative sign. The row operations are suggestions. Lean checks the combinations against the original equations in each frame, verifies the necessary value tests, and checks the addition of the resulting global offset forms.

## Fifth-column rejection

[covers.py](covers.py) uses the same exact-cover recursion for transversals, spreads and partitions. A node records an uncovered object, its branch count and one address per proposed child. Lean checks that the children include every still available choice through the object. For a partition the terminal address encodes a pair of disjoint blocks or an index of a nine-row set. At parameter zero numerical permutations reduce the first transversal to two representatives. The kernel checks the permutations on blocks and points and the action on the first transversal.

[packing.py](packing.py) writes little-endian fields in bounded hexadecimal literals. The generated numerical files import the general proofs. The two endpoints are [UniformSigns](../../../../lean/MathProofs/TomarPencil/UniformSigns.lean) and [CoverEndings](../../../../lean/MathProofs/TomarPencil/CoverEndings.lean).
