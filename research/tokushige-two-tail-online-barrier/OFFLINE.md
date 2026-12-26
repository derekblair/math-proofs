# Two fixed blocks obstruct arbitrary-start offline rounding
 
The online barrier can be sharpened in a different direction. Starting with
fifth-row centered counts (2,-2,1) and sixth-row centered counts (5,-2,-2),
take two six-column blocks with tail histogram pairs
 
* ((0,6,0),(0,0,6))
* ((0,0,6),(0,0,6)).
 
The start is in its respective bands [-4,5] and [-5,6]. All nine choices
of two common rotations fail at the **final** state, not just at an
intermediate state. The start is a possible pair of centered histograms
already at length 7 (add 2 to each entry in both rows). This rules out a lift
that promises arbitrary legal starting states and takes these block
markings as fixed. It does not rule out offline adjustment of the original
marking, alternate blocks, independently selectable valid colorings within
blocks, or the full conjecture.
 
The same two blocks break a tempting LP rounding lemma. Giving rotations
0 and 1 probability one-half in each block realizes the **integral**
displacement ((-1,2,-1),(-4,2,2)) from the displayed start to the ideally
centered state ((1,0,0),(1,0,0)); nonetheless no integer choices restore
the allowed bands. The two losses are exact statements in
`OfflineBarrier.lean`.
 
## Replays and contrast
 
Lean 4.34.1:
 
    export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
    lean -j 1 -o OnlineBarrier.olean OnlineBarrier.lean
    lean -j 1 OfflineBarrier.lean
 
Both new theorem ancestries report only `propext`.
 
In contrast, from the *specific* start ((1,0,0),(1,0,0)) every sequence of
up to four blocks admitted an offline terminal rotation in an exhaustive
C++ check. The check uses the 261 nonzero paired histogram orbit types:
the 784 length-six actions contain all centered outcomes of the
length-three actions by adding 1 to each histogram entry; Burnside gives
(784+2)/3=262 orbits including zero. Order is irrelevant offline; three
identical types can cancel exactly and zero types contribute nothing. The
source `offline.cpp` evaluates the remaining length 0–4 multisets by exact
integer arithmetic. Replay with:
 
    g++ -O3 -std=c++17 -Wall -Wextra offline.cpp -o offline
    ./offline 4 | diff -u offline-four.log -
 
The 197,761,005 length-four multisets have zero failures. These positive
computer-assisted counts are not Lean-verified and do not cover five or
more blocks, arbitrary starts, or the original globally coupled coloring
problem. The negative two-block certificate is standalone Lean-checked.
