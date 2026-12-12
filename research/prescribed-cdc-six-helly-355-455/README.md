# Six-mark common centers: (3,5,5) and (4,5,5)

Both support patterns are complete scoped computer-assisted results.
The [two-H theorem](../prescribed-cdc-two-rich-arms/TWO-RICH.md) handles
two horizontally rich five-supported arms. The other cases are:

* (3,5,5): [one H](355-one-h/ONE-H-355.md), [neither H](355-no-h/NO-H-355.md).
* [(4,5,5)](455/COMPLETE-455.md): the single inherited candidate after
  relaxed screening is eliminated by an exact thin ancestry trace
  and restoration of full actual small-arm profiles. A separate direct
  check verifies all 95 recorded exact root cases.

Run `bash replay.sh` with C++20, Python and Lean 4.27. The optional
argument is a verified ordinary five-mark profile catalogue. The replay
reconstructs and checks shared inputs rather than duplicating them.
The largest terminal and closure tests are exact C++ computations.
Lean checks local cut, inverse and skeleton properties, not the entire
proof. The six-mark problem remains open for (5,5,5) and common centers
with an arm using all six labels.
