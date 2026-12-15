# Exact 280-bit seed optimum for a quaternary ideal refresh group

This is a finite-group Fourier calculation for an **ideal hidden additive refresh pad**, not a KEM, an encryption proposal, a side-channel claim, or an implementation. Under the explicitly fixed sufficient certificate
\[
                 K\lambda^2<1,\qquad K=100\cdot15\cdot8759\cdot2^{256},
\]
a pad on a group of order \(2^{512}\) can use exactly 280 hidden fair bits if the group is
\[
                 Q=(\mathbb Z/4)^{232}\times(\mathbb Z/2)^{48}.
\]
This is optimal for that certificate even if arbitrary other finite abelian groups of that cardinality are considered for the lower bound. It changes the **group law** relative to the earlier binary-XOR setting, so it does not prove an unrestricted 280-bit optimum on \((\mathbb Z/2)^{512}\). At the same budget, the natural binary subclass retaining all 280 raw seed coordinates and adjoining quadratic coordinates cannot meet the certificate.

Here \(\lambda=\max_{\chi\ne1}|\mathbb E[\chi(R)]|\), directly using all nontrivial additive characters. Outer affine-map modes may be disclosed in their entirety as long as their choice precedes the independent hidden seed and the observer is not given any seed or pad-dependent readout. Each conditional spectrum has the same bound, and a partial readout only forms mixtures of these spectra. This is the same scope restriction for all comparison constructions.

## Teichmüller differences with an elementary explicit group law

Let \(E=\mathbb F_{2^m}\), \(N=2^m\), and let \(\sigma\) be the inverse of the squaring map on \(E\). It is additive, and \(\sigma(x^2)=x\). Use pairs in \(E\times E\) with group law
\[
 (a,b)+(c,d)=(a+c,\ b+d+\sigma(ac)).
\]
Bilinearity of the symmetric cocycle \(\sigma(ac)\) proves associativity; the inverse of \((a,b)\) is \((a,b+a)\), and twice \((a,b)\) equals \((0,a)\). Choosing a binary basis \(e_j\) of \(E\), the generators \((e_j,0)\) give a coordinate isomorphism with \((\mathbb Z/4)^m\): a relation modulo four first has every coefficient even by looking at the first coordinate, and then has every coefficient zero by looking at the second. Cardinalities agree. This is the additive version of the classical Teichmüller relative difference set, not a new claim about difference sets. See [Schmidt and Zhou, Planar functions over fields of characteristic two](https://math.uni-paderborn.de/fileadmin-eim/mathematik/AG-Diskrete_Mathematik/Publications-schmidt/planar.pdf), §2.

Take \(T=\{(x,0):x\in E\}\). For each \(\delta\ne0\),
\[
 (x+\delta,0)-(x,0)=(\delta,\sigma(x\delta)).
\]
Multiplication by \(\delta\) and then \(\sigma\) is a bijection. Thus ordered differences from \(T\) contain every point off \(H=\{0\}\times E\) exactly once, no nonzero point of \(H\), and zero \(N\) times. For any nontrivial character \(\chi\),
\[
 \left|\frac1N\sum_{t\in T}\chi(t)\right|^2
 =\frac1N+\frac{1}{N^2}\sum_{g\notin H}\chi(g)
 =\begin{cases}0,& \chi|_H=1,\\1/N,&\chi|_H\ne1.\end{cases}
\]
This uses only additive character orthogonality. Every character of an additive quotient pulls back to a character of the source, preserving nontriviality for a surjective quotient. For \(m=280\), retain 232 of the 280 quaternary coordinates and reduce the remaining 48 modulo two. The quotient has \(2^{512}\) elements and the image of \(H=2G\) is \(2Q\ne0\), so some quotient characters do attain the nonzero magnitude. A uniform \(x\) takes exactly 280 fair bits and gives precisely \(\lambda=2^{-140}\). In fact any quotient with \(u+v\le280\), \(u>0\) and additive type \((\mathbb Z/4)^u\times(\mathbb Z/2)^v\) has this same magnitude.

## Exact seed lower bound in this certificate

For any law \(\mu\) on an abelian group of size \(D=2^{512}\) sampled with at most \(b\) hidden bits, support size is at most \(2^b\). Parseval and Cauchy give
\[
 1+(D-1)\lambda^2\ge D\sum_g\mu(g)^2\ge 2^{512-b}.
\]
For \(b\le279\), the exact integer inequality \(K(2^{233}-1)\ge 2^{512}-1\) rules out the strict certificate. For \(b=280\) in the constructed group, \(K<2^{280}\), so the certificate passes. This proves the stated optimum. It also applies mode by mode if full mode disclosure is allowed, as each conditional law still has support at most \(2^b\).

## A rigorous binary quadratic obstruction

Consider a binary output of the form \((x,F(x))\), retaining all \(m=280\) uniform raw bits \(x\), where \(F:\mathbb F_2^m\to\mathbb F_2^{232}\) has quadratic coordinates. For a quadratic component \(q=b\cdot F\), its polar form is alternating bilinear. If its radical has dimension \(k\), squaring the Walsh sum and translating by a difference variable gives
\[
 |W_q(a)|^2=2^m\sum_{h\in\mathrm{rad}}\!(-1)^{q(h)+q(0)+a\cdot h}.
\]
The restricted exponent \(q(h)+q(0)\) is linear on the radical. Thus some \(a\) makes the maximum exactly \(2^{(m+k)/2}\) in absolute value, and \(k\) is even since an alternating form has even rank. Because all raw coordinates are retained, every \(a\) can be tested by an output character. If any nonzero \(b\) has \(k\ge2\), the normalized squared bias is at least \(2^{-278}\), and \(K>2^{278}\) fails the certificate.

If the certificate passes, every nonzero component \(b\cdot F\) is therefore bent. For any output \(y\),
\[
 |F^{-1}(y)|
 = 2^{-r}\Big(2^m+\sum_{b\ne0}(-1)^{b\cdot y} W_{b\cdot F}(0)\Big),
 \quad r=232.
\]
Each Walsh number is \(\pm 2^{m/2}\), and there are an odd number \(2^r-1\) of terms. The expression is \(2^{m/2-r}\) times an odd integer. Its integrality forces \(r\le m/2=140\), contradiction. This proof does not rule out nonquadratic binary samplers or samplers that do not retain all raw coordinates.

## Checks and defensive scope

The Lean certificate checks cocycle associativity, the exact difference identity and its bijective fibers under the stated square-root hypotheses, and the exact numerical inequalities. The synthetic JS replay checks all 5,460 ordered differences in six small fields plus 14,304 exact characters of 77 additive quotients. The general Fourier, support and quadratic arguments above are written, not end-to-end formalized. The group embedding of an application secret and the restrictions on refresh/seed access are assumptions of an ideal storage model. No ciphertext protocol, real target, testing, deployment, attack replication, security improvement for ML-KEM, or priority claim is included.
