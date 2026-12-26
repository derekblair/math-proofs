# Effective complete diagonals from rational derivative vectors

The following elementary form of Lipshitz's diagonal elimination
is enough for the vertex-integrity algorithm. No numerical
specialization of the symbolic exponent field is required.

**Lemma.** Let $K$ be an effective field of characteristic zero
(in particular $K=\mathbb Q(\beta_1,\ldots,\beta_m)$). Suppose
$f(v,y_1,\ldots,y_s)$ is a formal power series which is supplied
as a rational linear combination of a finite vector of formal
series $G$, and a rational matrix $A_x$ is supplied for each
variable $x$ so that $D_x G=A_xG$. Then a nonzero ordinary
differential operator in $K[t]\langle D_t\rangle$ annihilating
the complete diagonal of $f$ is effectively computable from
the supplied coefficient vector and matrices.

### Formal substitution and residue

Put $Y=y_1\cdots y_s$ (empty product one) and define
\[
 F(t,y)=Y^{-1} f(t/Y,y).
\]
This belongs to
\[
 \mathcal L((t)),\qquad
 \mathcal L=K((y_1))\cdots((y_s)),
\]
with $t$ as the outermost Laurent variable. In fact, for
each coefficient of $t^a$ we have taken a formal power series in
the $y$ variables and multiplied it by $Y^{-a-1}$; it lies in
$K[[y_1,\ldots,y_s]][y_1^{-1},\ldots,y_s^{-1}]$, which
embeds in $\mathcal L$. The coefficientwise map respects
products since every coefficient in $t$ is a finite convolution.
It extends to substituted rational functions, by clearing
denominators and passing to the iterated Laurent field. No
denominator which was nonzero can become identically zero:
$v=t/Y$ is an invertible monomial change on rational
function fields. A Laurent expansion in $t$ permits poles at
$t=0$ in the intermediate rational coefficients. The
derivations in all variables extend coefficientwise, with
the usual field quotient rule.

Let $\operatorname{Res}_y$ extract the coefficient of
$y_1^{-1}\cdots y_s^{-1}$ successively in the inner field,
then apply this operation to each coefficient of $t$.
For an original monomial $v^a y^\nu$, the transformed
monomial is $t^a y^{\nu-(a+1)\mathbf 1}$, so its residue
is $t^a$ exactly when $\nu=a\mathbf 1$. Thus
$\operatorname{Res}_y F=\operatorname{Diag} f(t)$.
For each $i$, $\operatorname{Res}_y D_{y_i} H=0$ for all
$H\in \mathcal L((t))$, by the coefficient rule for Laurent
differentiation. Residue commutes with $D_t$ and with
multiplication by $K[t]$.

### A finite linear system

The chain rule converts the original rational derivative
matrices into rational matrices for the substituted vector in
the variables $(t,y)$. The factor $Y^{-1}$ is part of the
rational vector representing $F$, not an extra basis
function. Write $r$ for the vector length and $d=s+1$ for
the number of variables. It is not necessary that the
basis functions be independent; a zero coefficient vector
always gives a true zero identity.

Choose one nonzero polynomial $Q\in K[t,y]$ clearing every
entry of every substituted derivative matrix and the row vector
for $F$. Write the matrices as $B_x/Q$ and the row for
$F$ as $p_0/Q$. Choose a constant $C\ge1$ bounding the total
degrees of $Q,p_0,B_x$. A row $p/Q^a$ times the substituted
basis, on applying a derivative $D_x$, is represented by
\[
 \frac{Q D_x p-a p D_x Q+pB_x}{Q^{a+1}}.
\]
Thus applying $j$ derivatives gives denominator $Q^{j+1}$
and numerator degree at most $C(j+1)$.
For each $L=1,2,\dots$ consider the operators
\[
 t^hD_t^jD_y^\alpha,\qquad 0\le h\le L,\quad j+|\alpha|\le L .
\]
Their applications to $F$ can be represented with common
denominator $Q^{L+1}$. Filling the denominator costs at most
$C(L-j-|\alpha|)$ in degree, and $t^h$ costs at most $L$;
the resulting numerator rows have degree at most $C(L+1)+L$.
The number of coefficient rows after expanding polynomials is
therefore at most
\[
 r\binom{C(L+1)+L+d}{d}=O(L^d)
\]
for the fixed rational system. The number of formal operator
columns is $(L+1)\binom{L+d}{d}=\Omega(L^{d+1})$.
Exact Gaussian elimination over effective $K$ consequently
produces a nonzero null vector for some $L$; trying successive
$L$ terminates. Normal-form differential monomials are
independent as formal operators, so the resulting
\[
 P=\sum_\alpha P_\alpha(t,D_t)D_y^\alpha
\]
is a nonzero operator with $PF=0$. No test of equality of
unknown formal series is used.

### Isolating a scalar annihilator

Choose a componentwise-minimal $\alpha_0$ among those with
$P_\alpha\ne0$ (for example take the lexicographically least
one). Multiply $PF=0$ by $y^{\alpha_0}$ and take
$\operatorname{Res}_y$. Formal integration by parts gives
\[
 \operatorname{Res}_y(y^{\alpha_0}D_y^\alpha F)
 =
 (-1)^{|\alpha|}
 \operatorname{Res}_y\big((D_y^\alpha y^{\alpha_0})F\big).
\]
If some $\alpha_i>(\alpha_0)_i$, this is zero; by minimality
all remaining supported terms have $\alpha=\alpha_0$. The sole
remaining coefficient is $(-1)^{|\alpha_0|}\alpha_0!$ times
$\operatorname{Res}_y F$, nonzero as a scalar in characteristic
zero. Operators in $t$ commute with multiplying by a $y$
monomial and taking residue. It follows that the nonzero
$P_{\alpha_0}(t,D_t)$ annihilates $\operatorname{Diag} f(t)$.
The proof includes $s=0$ with empty residue.

### Explicit derivative system for the application

For the vertex-integrity pencil one has, with $\beta_i$ constant
under all derivations,
\[
 U(v,y)=\prod_i A_i(v,y)^{\beta_i},\qquad
 L_j(y_j)=\sum_{\ell\ge0}\frac{y_j^\ell}{\ell+1}.
\]
Here the $A_i$ are polynomial formal units with constant
term one; the symbolic powers are defined by binomial series.
Use the $2^s$ functions $U\prod_{j\in I}L_j$ for
$I\subseteq\{1,\ldots,s\}$. The derivative of $U$ is $U$
times $\sum_i\beta_iD_xA_i/A_i$; the univariate identity
$L_j'=1/[y_j(1-y_j)]-L_j/y_j$ replaces a differentiated
$L_j$ by a rational combination of $1$ and $L_j$.
This gives all required rational matrices explicitly.
The numerator's prefactor is attached to the row representing
the scalar series. Thus a certified nonzero operator is
computed uniformly over $\mathbb Q(\beta)$ for every template.

This is a specialization of the classical
[Lipshitz diagonal theorem](https://doi.org/10.1016/0021-8693(88)90166-4);
for a modern arbitrary-characteristic-zero treatment and sharper
degree bounds see Chen, Chyzak, Ma and Zhu,
[*Single-exponential bounds for diagonals of D-finite power
series*](https://arxiv.org/html/2506.22011v2#S4.SS2), §§2 and
4.2, Theorem 4.20 in the HTML numbering. No general symbolic
package implementation or black-box operator recovery is assumed.
