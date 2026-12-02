# A three-spoke K3,3-minor witness

[The proof and benchmark](PROOF.md) add a sound witness branch for two connected vertex sets each meeting three visible spokes. It can detect a provisional configuration for which no four-port alternating-path witness exists. The checker still branches on the legitimate equalities of real labels; it never rejects solely because a provisional drawing is nonplanar.

Run `sh REPLAY.sh` in this directory for positive and negative controls and the 26 same-placement benchmark. The exact visits fell from 4,221 to 4,190; this is not a runtime claim or a new geometry closure.
