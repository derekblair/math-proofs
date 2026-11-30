# First 15 finite slabs checked in Lean

On the sharp cover, every intensity interval in the first 15 adjoining
sample-size slabs, (n=1) through (n=18), has passed Lean kernel replay.
The theorem `checkedSlabFamily1_18` uses only the standard axioms.
The other sample sizes remain unverified by this replay.

Generate the directed TSV as described in [FINITE-SHARP-LEAN.md](FINITE-SHARP-LEAN.md),
then run:

    bash VerifyFiniteFirst18.sh finite-sharp.tsv lean -j1 --stdin

Input SHA-256:
`c033dcad406adfb646fba4d826c5007106baee442a8b2788354dba7ee2deecac`.
The generated port of the small certificate is byte-for-byte reproducible.
