# Order-26 bridge for the n−14 leaf-parent cutoff

The [proof](PROOF.md) extends the [stable theorem](../sumner-deficit14-stable-complete/PROOF.md)
to order 26. Every qualifying oriented 26-vertex tree embeds into every
49-vertex tournament. Exactly 200,266,501 classes qualify, modulo
orientation-preserving isomorphism and global reversal. The difference
of three from the stable count is an explicit normalization correction,
not three uncovered trees.

The bridge supplies exact certificates at the smaller host for all
14,569 low literal residues and independently completes the required
order-13 branches in host 24. It makes no claim for order 25, for the
unrestricted conjecture, or for end-to-end Lean verification.

Run `bash replay.sh` to verify the manifests and regenerate the exact
arithmetic/adaptive certificates, or add `--fresh` to reconstruct the
native census and literal rosters too. Python 3, Node.js and GNU coreutils
are required; the fresh reconstruction also needs a C++20 compiler.
