# Two-tail online rotation barrier
 
[Tokushige's problem](https://arxiv.org/pdf/2406.19945v3#page=7) asks for all
three diagonal-shift distance bounds for each row. The first-five method
restores already marked blocks of length three or six, balanced in the first
four rows, by one common cyclic rotation. A natural way to seek a sixth row
is to keep the fifth- and sixth-row bands at every reinsertion and use
nothing about each new block beyond its two hue histograms.
 
That black-box online strategy cannot work: an adaptive adversary forces
one of those two bands to fail in at most three blocks, even from the
centered state ((1,0,0),(1,0,0)). In the model, the adversary supplies
a block step d in {1,2} and two nonnegative histograms of total 3d.
A responder chooses a common rotation, adding the shifted histograms
and subtracting d from each entry. The bands are [-4,5] and [-5,6].
The adversary sees each rotation before selecting its next histograms.
 
The local input relaxation is genuine: for any fixed balanced block
marking and either extra row, assign the center digits coordinate by
coordinate to realize the chosen hue sequence. This does not force an
actual algorithm to use those blocks or that marking, and in particular
does not supply one fixed list of centers defeating offline choices.
 
## Replay
 
* `lean OnlineBarrier.lean` checks the explicit three-move adversary,
  all its legal block histograms and all 27 responder paths in Lean
  4.34.1. Both reported theorems depend only on `propext`.
* `g++ -O3 -std=c++17 -Wall -Wextra game.cpp -o game` builds an
  independent fixed-point search. `./game 4 5 2` starts with all 8,100
  legal states and 884 adversary actions; after rounds one, two and
  three it retains 3,069, 288 and zero winning states, respectively.
  `./game 4 5 1` allows only three-column blocks: the initial state
  survives 15 rounds but not 16. Lean checks the explicit three-move
  certificate, not these whole-state fixed-point counts.
 
## What is not verified
 
No offline rotation obstruction or construction, first-six statement,
full Tokushige proof, or priority claim is made. A promising next test is
offline assignment of all rotations, where identical triples of block
types can contribute exactly the centered zero.
