# Full near-dyadic comparison at exponent 30

[The proof](proof.md) extends the [full comparison through exponent 29](../erdos1160-near-dyadic-full-29/README.md) to exponent 30. It uses a sharper center/derived marker allocation, first-cocycle orbit counts, and a two-step elementary factor count. The Witt stabilizer change of coordinates lifts because it preserves the first central extension class; coprime lift conjugacy lets the lift commute with the chosen order-three action. No group catalogue is used at this exponent.

Run `sha256sum -c SOURCE.sha256` and compare `python3 control.py` to the bundled exact replay. Independent written-proof audit and exact replay passed. This is a comparison for the entire order at a=30, not a proof for a≥31, an end-to-end Lean proof, or the full conjecture.
