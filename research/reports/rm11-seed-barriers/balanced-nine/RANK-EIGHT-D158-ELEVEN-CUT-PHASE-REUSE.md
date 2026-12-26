# Experimental reuse of the rank-six phase result

For an integer function a(x) on binary vectors, write
v(y) = sum_x a(x) (-1)^(x dot y). The character is exactly
the product of (1-2*x_i*y_i) across coordinates. All terms of degree
three and above are therefore zero modulo eight. The constant,
linear and quadratic integer coefficients have factors 1, 2 and 4,
respectively.

If every v(y) is 2 modulo 4, the constant has residue 2 and evaluation
on each coordinate axis shows that every linear coefficient is also
divisible by 4. Consequently (v(y)-2)/4 modulo 2 is a Boolean
polynomial of degree at most two. Its complement, (v(y) mod 8 = 2),
is also quadratic. In the scalar palette v(y)=A(y)-3T(y) is such an
integral Walsh transform, and the sign bits use exactly that rule.
The global mod-4 premise is the existing XOR target. This shows
that the low-axis rank-six result and radical phase can be reused
after the scalar checks. It does not change the scalar palette or
the later Walsh, sign-compatibility, or capacity requirements.

The experiment preserves an optional differential check against
the full phase-rank and direct support scan. An independent Python
checker exercised 2,400 exact weighted Walsh inputs and an equal
number of nonquadratic negative controls. The native full-replay
differential and timing are not yet published; the production
coverage does not use this variant. The degree argument is written,
not kernel checked in Lean.
