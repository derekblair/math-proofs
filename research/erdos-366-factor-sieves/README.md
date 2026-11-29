# Erdős #366: exact finite replays and factor-first algorithms

This dossier contains two independent scopes. The unrestricted existence question remains open.

- [All cube-full successors](whole-band-1e27/README.md): exact search of the new band (10^26,10^27] with 2,482,329,060 successors, independent prime-power census, zero forward pairs.
- [Perfect-power successors](perfect-power-branches/README.md): seven separately stated restricted searches. The elementary factor split gives a bit-complexity advantage over an exact scan of each base when the Euler totient of the exponent is at most four. Results beyond 10^27 here cover only the given perfect-power families.

Source, scripts, finite-check receipts, and pinning instructions are included. Each directory is a standalone replay and does not change the repository's main Lean build or its toolchain. Lean checks the arithmetic, not the end-to-end C++ sweeps. See the linked READMEs for requirements and the optional full replays.
