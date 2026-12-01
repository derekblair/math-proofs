# Consecutive cubefull integers to Mordell equations

The two parity-dependent scalings, positivity, exact recovery from the coordinate, and odd-sum recovery of both input integers are proved over integers. The earlier canonical normal form supplies a cube representation with radical of the coefficient dividing the base, and a verified constructor supplies a pair of such cube representations from consecutive naturals.

This verifies an arithmetic transfer, not completeness of a Mordell catalog, any catalog row, search software, numerical bounds, or Erdős Problem #366.

Compile the exact CubefullNormalForm.lean (SHA256 951aa3a6dcf244835fd83b32e593e9939e6e930de7b28c62805ae6ceb5a0d38c) first under pinned Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. Set LEAN_PATH to the local output directories and installed Mathlib library directories, then run `lean -o CubefullMordell.olean CubefullMordell.lean` followed by `lean Audit.lean`.

The exact dependency CubefullNormalForm.lean is available in the sibling erdos366-cubefull-normal-form-lean folder and is not duplicated here.
