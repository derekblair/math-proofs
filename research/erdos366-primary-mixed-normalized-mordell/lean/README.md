# Lower square and upper cube: signed Mordell transfer

The oriented pair U=d*a², V=q*b³, V=U+1 corresponds exactly to a positive Mordell point with Y²=X³−d³q², with explicit integral coordinate divisibility and transported conditions d|a and radical(q)|b. The forward and reverse scales are exact. Any witnessed pair automatically has gcd(d,q)=1. For squarefree d and cube-free q with disjoint support, all prime exponents in d³q² are at most four, so in particular its negative is a sixth-power-free Mordell constant.

This packet verifies arithmetic only, not a catalogue, any enumeration, or Erdős Problem #366.

Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. Set LEAN_PATH to the local output directory and installed Mathlib library directories, compile `lean -o CubefullMixedMordell.olean CubefullMixedMordell.lean`, then independently run `lean Audit.lean`.
