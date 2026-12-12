# Kernel-checked arithmetic for the nine-image atlas

This is the arithmetic layer for the published order-two,
displacement-image-size-nine certificate atlas, not the entire
metabelian graph theorem. A fresh extraction of the 150 charts and 11,579
nodes yields 48,956 explicit integer identities and 10,097 direct
nonzero image evaluations. No HNF implementation is trusted by Lean:
the integer producer uses elementary row operations to emit a signed
integer combination, and the kernel checks each scaled identity with
`decide`. In the optional Mathlib replay, the abstract theorem is linked
to annihilation in any concrete odd finite abelian group.

| Batch role | Count |
| --- | ---: |
| Child basis row from the parent and the actual added collision row | 47,474 |
| Tape return belongs to the current 2-saturated relation span | 647 |
| Nonzero displacement-coordinate row belongs to that span | 203 |
| Relation forces failure of a proper mark | 632 |
| Direct finite nonzero image assertion, independently reduced mod 3 or 9 | 10,097 |

Run `JOBS=4 sh replay.sh /path/to/lean` with Lean 4.27.0 and Python 3
with SymPy 1.14. The optional second argument is a directory with the
published atlas's `verify.py` and `charts.json`, used when running
this folder by itself. The extracted JSONL is checked against the
full recorded SHA-256. The proof term runs in Lean's kernel, not
`native_decide`. The independent arithmetic/semantic interface is
`sh replay-semantic.sh /path/to/mathlib4` with the pinned Mathlib
v4.27.0 checkout and Lean on PATH.

What remains: the finite chart key-set and geometry are still supplied
by the exact written/Python atlas, and a Lean theorem does not yet
relate every generated row and DAG edge back to every graph trace.
The checker does not prove that every atlas node was extracted, nor
formalize the full size-nine or the overall Schreier theorem by itself.
