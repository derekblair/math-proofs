# A certified finite-field shortcut for the exact counter

The [normal rational backend](MACAULAY.md) remains the method
that guarantees exact evaluation in fixed-parameter time.
This module optionally bypasses rational arithmetic for a
prime when each queried coordinate can be certified by
row elimination in that prime field.

## Unit denominators along a bounded path

All columns of A are nonnegative and each has some positive
entry. Along the chosen column path from zero, every coordinate
of b is at most its target coordinate, which is strictly less
than the current prime p in the Wilson lift. In any fibre term
Au=b, choose a positive row of column j. This gives

```
     u_j ≤ A[i,j] u_j ≤ b_i < p.
```

Thus every u_j! is a unit modulo p, even for derivatives:
differentiating a term by a nonnegative derivative vector
either kills it or changes it to another factorial-normalized
term at a componentwise smaller nonnegative parameter.
The same Euler, toric and shift identities therefore hold
over the finite field. No prime-avoidance assumption about
the rational Weyl basis or a matrix determinant is used.

## Certification, fallback and results

The [same row-forcing principle](RowForcing.lean) is valid over
a prime field. Accept a step only if the desired coordinates
are independent of all free variables after elimination. If
any step fails, return no residue from this shortcut. The
unmodified exact rational algorithm then provides the residue.
This is a sound acceleration, not a guarantee that any given
prime or set of weights will be forced modulo p.

The default [complete counter](count-integrity.py) tries one
bounded depth of this finite-field route before the rational
fallback. Pass `--rational` to compare without the shortcut.
The signed-window modules continue to use their established
rational backend.

Lean checks the denominator-unit lemma. In a fixed quadratic
configuration, 13 of 32 tested paths were directly forced at
depth one; all 13 agree with literal residues. The other 19
were correctly rejected as unforced at that depth. For a
matched sample of six successful paths, this machine took
about 1.60 seconds in rational elimination and 0.18 seconds
modulo p in the same run. This roughly ninefold observed
gain applies to those accepted paths, not to all inputs or
to the entire algorithm. The connected seven-element poset
fixture still returns 288 both with and without the shortcut,
including exact separator discovery. No full Lean machine
or bit-complexity theorem is claimed.
