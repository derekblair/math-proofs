# Uniform weighted marked demand, not the whole conjecture

Read [the statement and allocation proof](proof.md). The previously constructed reservoirs fund the weighted marked part at every exponent from 33 onward. The unrestricted moving part is not covered.

Run `sha256sum -c SOURCE.sha256`, then `python3 control.py` and compare to REPLAY.log. The first segment makes exact integer comparisons (allow a few minutes); the second checks integer exponents for the conservative uniform bounds. The final infinite-segment implication is proved algebraically in proof.md.
