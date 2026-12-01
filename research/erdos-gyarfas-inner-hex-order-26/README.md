# Four-socket interiors in the width-15 inner hex

For either of two specified disconnected-12-face inner-hex motifs at projective-plane width 15, assume the original cubic polyhedral graph has no cycles of lengths 4, 8, 16 or 32. If all four sockets enter the disk, the connected interior must have at least 28 vertices. The proof splits into [the 2-connected branch (432 exact search rows)](Joint.md) and [the unique-bridge branch (788 exact search rows)](Bridge.md), including coincident inside endpoints. Both enumerate whole degree completions against the concrete rim scaffold. Larger interiors and the three-socket branch remain open. This is not full width 15, a resolution of the conjecture, or Lean verification.

Run `sh run-cold-check.sh` with Python 3, a C++ compiler, and standard shell/archive tools. Both source bundles and their fixed inventories are pinned.
