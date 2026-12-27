# A finite first-collision bound for radix digit words

See [paper.pdf](paper.pdf) (one-page conventional typeset note), [paper.tex](paper.tex) and [EVIDENCE.md](EVIDENCE.md). The exact Lean source and author replay are in certificate/. This is a formalization/refinement of Wang–Tang Proposition 5.4; not a new named conjecture or priority claim. The mathematical certificate independently replayed byte-identically.

Replay, on the supported host and with existing pinned cache: cd certificate; sha256sum -c MANIFEST.sha256; bash replay.sh 49152 (Bakkie), or 24576 (Nibbles). The original packet's README is historical; current independent review is recorded in EVIDENCE.md.
