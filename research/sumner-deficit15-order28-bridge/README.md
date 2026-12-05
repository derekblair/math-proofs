# Order-28 bridge for Sumner’s n−15 leaf-parent family

The [proof](PROOF.md) and [pinned dependencies](DEPENDENCIES.md) cover all 1,051,052,637 qualifying classes at order 28, modulo oriented isomorphism and global reversal, in tournaments on 53 vertices. The separately verified stable statement covers orders 29 and up. This is not an order-27 theorem, unrestricted Sumner, a priority claim or an end-to-end Lean proof.

Run `python3 check.py` for exact normalization, the giant outward downward control, a native structural tail and all 126,741 adaptive checks. Add `--fresh` to regenerate the native order-28 small outward atlas; `--fresh-all` also regenerates the stable giant stream used in the downward proof. Requires Python 3, C++20, Node.js and GNU shell utilities. Set `JOBS=1` to use one adaptive worker.
