# Full near-dyadic comparison at exponent 33

[The proof](proof.md) and exact control extend the [previous whole-group comparison](../erdos1160-near-dyadic-full-32/README.md) through exponent 33. They sharpen the semilinear first moving class count and the linear syzygy count after a fixed, moving, fixed sequence, without assuming the Sylow subgroups normal or reducing the scope of the action.

Run `sha256sum -c SOURCE.sha256` then compare `python3 control.py` with the exact replay. This is a catalogue-independent comparison for the entire group count at exponent 33, not a claim for larger exponents or an end-to-end Lean proof.

Replay the small semilinear first-class enumeration with `python3 orbit-control.py`; it counts 16 total, 3 singular, and 12 regular options after separating the zero option.
