# Adversarial Review 4: NEW-1 (`NOTE_ore_beta.md` + `iter3_exact.py`, `iter3_float.py`)

- **(a) Distinctness in `h + Π + Δ ≤ Σ_{a∈A} deg_G(a)` — OK.**
  In simple $G=G[V(H)]$, $v\in X$, $A=N_H(v)\subseteq Y$, $B=V\setminus N_G[v]$ give $v\notin A$, $A\cap B=\emptyset$, $v\notin B$, and $B_X\cap B_Y=\emptyset$. Thus the three edge sets $E_H(A,B_X)$ (size $h$), $E_G(A,B_Y)\cup(E_G(A,B_X)\setminus E(H))$ (size $\Pi$), and $\{va:a\in A\}$ (size $\Delta$) are pairwise disjoint subsets of $E_G(A,V\setminus A)$, each edge having exactly one endpoint in $A$ and contributing $1$ to $\sum_{a\in A}\deg_G(a)$. (Dropping $+\Delta$ in $h\le\mathcal{A}-\Pi$ is valid since $\Delta\ge 0$.)

- **(b) Budget `Σ_{a∈A} deg_G(a) ≤ Δ(σ − Δ)` — OK.**
  For every $a\in A$, $va\in E(H)$, so $\deg_G(a)+\deg_G(v)\le\sigma_G(H)=\sigma$ (both degrees and $\sigma$ taken in the same reduced host $G[V(H)]$). Summing over $|A|=\Delta$ yields $\sum_{a\in A}\deg_G(a)\le \Delta(\sigma-\deg_G(v))\le \Delta(\sigma-\Delta)=:\mathcal{A}$ because $H\subseteq G\Rightarrow \deg_G(v)\ge\deg_H(v)=\Delta\ge 0$.

- **(c) `S ≤ hE/(h+E)` — OK.**
  Assumes $E=|E(F)|\ge 1$ (so $h+E\ge 1>0$; $E=0$ is handled separately by $|E(H)|\le\mathcal{A}\le\sigma^2/4$). Since $A\cap B=\emptyset$, each $x\in B_X$ satisfies $h_x+f_x\le\deg_H(x)\le\Delta$. For $p=E/(h+E)$, $q=h/(h+E)$ ($p+q=1$), $(p^2 h_x+q^2 f_x)(h_x+f_x)-h_x f_x=(p h_x-q f_x)^2\ge 0$, so $h_x f_x/\Delta\le h_x f_x/(h_x+f_x)\le p^2 h_x+q^2 f_x$ (including $h_x+f_x=0$ and $h=0$). Summing over $B_X$ with $\sum h_x=h$, $\sum f_x=E$ gives $S\le p^2 h+q^2 E=hE/(h+E)$.

- **(d) Quadratic step and which root — OK.**
  For $E\ge 1$, $\Delta_F\ge 1$, $k=\Delta/\Delta_F\ge 1$, (2) and (c) give $\Pi\ge k(E-S)\ge kE^2/(h+E)$. Set $w:=\mathcal{A}+E-\Pi$. By (5), $h\le\mathcal{A}-\Pi$, so $w\ge h+E\ge 1>0$. Since $\Pi\ge 0$, $\Pi w\ge\Pi(h+E)\ge kE^2$, i.e. $q(w):=w^2-(\mathcal{A}+E)w+kE^2\le 0$. Because $q$ is monic convex, $q(w)\le 0$ forces $\mathrm{disc}=(\mathcal{A}+E)^2-4kE^2\ge 0$ (otherwise infeasible) and $w_-\le w\le w_+$, so $|E(H)|\le w\le w_+$ (larger root is the correct upper bound). Together with $h\le\Delta^2\Rightarrow |E(H)|\le b_1$, $|E(H)|\le\min(b_1,w_+)$.

- **(e) Simultaneous use of (1) and (5) — OK.**
  Both are valid inequalities on the same fixed integers of a single instance $(G,H,v)$; there is no double-spending. Indeed $h+\Delta=|E_H(A,B_X)|+|E_H(A,\{v\})|\le|E_H(A)|\le\Delta(\sigma-\deg_G(v))-\Pi\le\mathcal{A}-\Pi$ (from KMP (2.3) directly), while (2.1)+(2.2)+(2.3) gives $|E(H)|\le\mathcal{A}-\Pi+E$; both hold simultaneously (any $\deg_G(v)>\Delta$ only adds slack to (5)).

- **(f) Checkers (`iter3_exact.py`, `iter3_float.py`) and two-stage logic — OK (minor float caveats, non-blocking).**
  - *`ok_interval` (`iter3_exact.py`)*: exact `Fraction` arithmetic; floats only pick tangent point $E_0\in[e_0,e_1]$ (valid for any $E_0$ by concavity of $\psi$, $c=t_1^2>0$). For $v>0$, $s_{\mathrm{hi}}=A_{\mathrm{hi}}+e_1\ge A+\varepsilon=s_{\mathrm{true}}$, $k_{\mathrm{lo}}e_0^2\le k\varepsilon^2$, we have $q_{\mathrm{true}}(v)\ge v^2-s_{\mathrm{hi}}v+k_{\mathrm{lo}}e_0^2\ge 0$ and $v\ge s_{\mathrm{hi}}/2\ge s_{\mathrm{true}}/2$ (vertex), which implies $v\ge w_+$ whenever $\mathrm{disc}\ge 0$.
  - *`boundE` (`iter3_float.py`)*: $\mathrm{disc}\le(A_{\mathrm{hi}}+e_1)^2-4k_{\mathrm{lo}}e_0^2\le\mathrm{disc\_hi}$, so $\mathrm{disc\_hi}<0\Rightarrow$ infeasible; else $w_+\le w$, $b_1$ uses exact $\psi$-peak monotonicity, and $\sup\min\le\min(\sup,\sup)$. `gam_hi2` validly bounds $\Gamma_{\beta_0}(d,s_1)$ over $d\in[c_0,d_{1e}]$ at fixed upper $s_1=\mathrm{up}(1-a_0)$ by monotonicity in $s$.
  - *Non-blocking float notes*: `iter3_float.py` assumes power-of-2 `NC` so `i/NC`, `1-a0`, `1-t0`, and `*NC` stay exact dyadics (holds for certified `NC=1024`, denom $\le 2^{31}\ll 2^{53}$); `*(1+4e-16)` covers two nested ops (`Ahi>=2^-32`, never subnormal); `dn(0.0)=-5e-324` biases safely outward in every call.
  - *Two-stage logic*: assuming prior $\beta_0=2982/10000$, $F_0=\min(\beta_0,g_{\beta_0})$ holds unconditionally for all bipartite strong cliques with $|E|\ge 1$ (including $|E|=1$, $u\le 1/2\Rightarrow u^2\le u(1-u)$). `verify_cell` never discards $(t,0)$ for $t\in(0,1)$ and always checks $e_0=0$, enforcing $v\ge t(1-t)$ ($E=0$ case) as well as $E\ge 1$ ($0<d\le t$, $d<r\le 1-t$, $\sup_r F_0(d/r)r^2=\min(\beta_0(1-t)^2,\Gamma_{\beta_0}(d,1-t))$). Hence $F_1\ge\min(F_0,T_6[F_0])$ is unconditionally valid (no fixed-point/induction needed across stages), and Stage 2 certifies $\sup T_6[F_1]\le 2975/10000$.
  - *Re-check*: Stage 2 re-verified from saved checkpoints (`iter3_exact.py`: 22,329 boxes; `iter3_float.py`: 29,701 boxes) plus 16 exact and 32 float Stage-1 cell spot-checks — all passed.

VERDICT: SURVIVES
