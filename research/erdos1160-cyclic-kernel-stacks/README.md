# Cyclic noninflated Frattini stacks

[The proof](proof.md) identifies a normal cyclic kernel in a particular type of fixed central tower. It counts the entire stack at a cost independent of its length once the order is fixed, and permits reordering inserted inflated classes. The initial fixed class must be charged together with the inserted layer; the later noninflated continuations incur no further degree-two growth.

Run `sha256sum -c SOURCE.sha256`, then compare `python3 control.py` to REPLAY.log. These 107 exact controls compute invariant degree-two cohomology via the normalized bar differential over small cyclic coefficient modules, using pure-Python unit elimination over the residue ring. The general bound is proved in the note, not inferred from these controls. No new complete order comparison or Lean verification is claimed.
