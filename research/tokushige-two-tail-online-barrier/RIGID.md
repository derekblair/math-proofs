# A rigid geometric block makes the offline obstruction exact
 
Take six columns whose first four entries are
 
    0000  0001  0002  0010  0100  0220
 
If the marking is required to balance those four rows exactly within
the block, the only possibilities are the three global cyclic shifts
of 010221. The Lean checker tests all 729 six-digit words rather than
assuming uniqueness from a found witness.
 
Use two copies of these four rows, with independent positions in the whole
word. For the two additional centers in the first copy, subtract 1 or 2
from the rigid word columnwise; for the second use subtraction by 2 in
both new rows. At a fixed residual state ((2,-2,1),(5,-2,-2)), even choosing
every internally balanced coloring of both blocks offline leaves no
solution to the two final row bands. This is stronger than fixing two
initial block colorings and considering their rotations only. It still
assumes this block decomposition and this residual marking.
 
rigid-control.py independently matches the three legal block markings and
exactly instantiates the fixed start in seven further columns. As a negative
control it exhibits a different seven-column starting marking that, combined
with allowed choices inside the same blocks, meets both target bands.
Consequently this example is explicitly not a counterexample to the
first-six problem or the full conjecture.
 
## Replays
 
    export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
    lean -j 1 -o OnlineBarrier.olean OnlineBarrier.lean
    lean -j 1 -o OfflineBarrier.olean OfflineBarrier.lean
    lean -j 1 -M 1600 RigidBarrier.lean | diff -u Rigid-Lean.log -
    python3 rigid-control.py | diff -u Rigid-Control.log -
 
The exact rigidity and fixed-residual obstruction are kernel-checked with
only propext and Quot.sound. The larger 19-column control is a separate
literal Python check, not part of the two Lean declarations. No novelty
priority or general first-six result asserted.
