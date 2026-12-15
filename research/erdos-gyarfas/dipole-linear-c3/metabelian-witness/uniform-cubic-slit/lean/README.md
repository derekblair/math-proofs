# Cubic affine slit: changing the origin
Run `bash replay.sh` with Lean 4.27.0 and existing compiled compatible Mathlib.
The theorem OrderTwoSlit.restrict_origin_cycle checks the complete reduction to the
cubic case: if T³ fixes b-a and (T³-I)a=(T-I)(T³-I)s, translating by -s
puts both shifts in Fix(T³). This subgroup inherits unique halving, proper marks,
and T(b-a)≠b-a. Its slit graph embeds in the original by adding the old origin
on every site; actual adjacency, cycle simplicity and lengths are preserved.
The C4/C8/C16/C32 existence theorem for T³=I remains an explicit callback,
not a consequence established in these sources.
