# Full near-dyadic comparison at exponent 32

[The proof](proof.md) and exact control extend the [previous whole-group comparison](../erdos1160-near-dyadic-full-31/README.md) through exponent 32. The new counting steps bound linear syzygies in the dependent quadratic branch, refine the rank-one projected involution branch, and extend the derived-marker allocation at the low-demand boundary.

In the mixed recurrence let `N` be the dimension of the quadratic forms on the retained elementary factor of rank `ell`, and let `h=s-ell-rr`. The cross-coefficient space invariant under both actions has dimension `ell h`. Because the splitting commutes with both actions, if the full simultaneous fixed space has dimension at most `m-R_i`, the remaining pure-complement coefficients span at most `m-R_i-N-ell h` dimensions. This is why the cross recurrence factors the exponent `m-N-ell h` before the common loss `R_i`. Using the larger *sigma*-fixed-only cross dimension in that prefactor would deduct the involution loss twice.

Use `sha256sum -c SOURCE.sha256` and compare `python3 control.py` to the exact replay. This is a catalogue-independent comparison for the entire group count at exponent 32, not a claim for any further finite exponent or an end-to-end Lean proof.
