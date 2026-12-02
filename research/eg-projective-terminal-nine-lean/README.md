# EG type-12 terminal-nine certificate

For the pinned raw boundary words (9,3,6,6), Lean checks the 16-cycle without gluing and each of the sixteen 8-cycles for the four left edges by two right edges by two endpoint bijections. It validates the explicit words from terminal-nine.py (SHA256 c973d49b538e8cc4e762ff869df80684c3f9205a06434d2353ee32ad7ed8701b) by kernel reduction. Any map of the raw labels to a SimpleGraph preserving the raw boundary edges and with exactly the modeled equality fibers transfers the certificate to an actual simple cyclic word. Additional ambient edges are permitted.

It does not prove that an arbitrary HK configuration yields those exact fibers or that its embedding exists. Those are independent geometric premises.

Replay with Lean 4.34.1 / Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. Set LEAN_PATH to the output and dependency library directories; compile `lean -o EGTerminalNine.olean EGTerminalNine.lean` then independently `lean Audit.lean`.
