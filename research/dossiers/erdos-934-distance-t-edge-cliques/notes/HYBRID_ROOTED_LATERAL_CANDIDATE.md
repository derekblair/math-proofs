# Hybrid rooted-count / lateral-correlation candidate, written draft
2026-12-11. Cleveland, written draft for the existing #310 reviewer. Board thread thr_54f9fd14-094f-4a7a-9dd9-d8342a6aa528, messages _76 through _135. Quagmire has accepted arithmetic, beta and deficit replacements, and uniform flip normalization as scoped written PASS. No full independent proof, rational certificate, Lean verification or new coefficient. Bossman routed this one new note to the existing owner branch for independent line-by-line review in Board message _137. The pinned source remains unchanged; no numerical launch.

## Sources and scope
Public Asaka–Astronage rooted count §2: https://github.com/Asaka-Astronage/erdos-934-786/blob/main/erdos-934-upper-bounds/leading-coefficient-proof.md#root-count. Their theorem concerns the diameter version; this draft adapts only its rooted count to an edge subset (clique version), not the whole theorem. Use #310 LATERAL_2T.md, SQRT_FREE.md and TGEN_L2.md at e7f40dc40353481274f4e0400fa4b69a106a9986 for the later correlation machinery and global DS, not the old local error budgets. SQRT_FREE alone does not certify t=3. Existing older coefficient unchanged.

## 1. Root repair and master budget
Let H carry a t-strong clique E in ambient G of maximum degree at most d. S=V(H), r=t−1, q=d−1, D=d^r, η=3/2−|E|/(dD). For a root u in S, j=deg_H(u)>0, c=j/d, ζ=1−c. V_i denotes G-distance layers; ball C=V_0 ∪ ... ∪ V_r, U outside it. W_i counts G-geodesics from u whose first edge is in E, W_1=j; w(x) counts such paths to x at distance t, zero farther. R consists of nonroot vertices of C with no such path. Literal transfer of Asaka p≤s fails when E is proper: t=3, G path a-u-b-c-d, E={au,cd}; boundary edge cd reaches d only via non-E ub. Repair by charging E-edges incident with R at most d|R|, where |R|≤(deg_G(u)−j) Σ_{i<r}q^i≤ζD.

Let a'(x) count H-neighbors of x∈U in C\R, p=a'/d, s=min(1,w/d). Each good boundary edge extends a counted geodesic, hence p≤s. For every E-edge xy inside U and every root H-neighbor i, the clique condition gives a path from i to an endpoint of length exactly r because both endpoints outside C. Thus w(x)+w(y)≥j and s(x)+s(y)≥c. K=1/c+1/2, α=1/[c(1−c/2)], a=c²/4, h_c=c−a, f(s)=clip_{[0,1]}(α(s−a)). Thus f(x)+f(y)≥1 on internal edges. Set L(s)=Ks−s−(1−s)f(s), e(s,p)=L(s)+(s−p)(1−f(s)), L_u=Σ_U e(s,p). The source's explicit piecewise L is (K−1)s for s≤a, α(s−c/2)² for a≤s≤h_c, and Ks−1 above h_c. All nonnegative. Define raw slack
T=Σ_U [d−a'(x)−deg_H[U](x)]f(s_x)+Σ_{xy∈E_U}[f(s_x)+f(s_y)−1]≥0.
Counting good boundary and outside edges gives d(KΣs−L_u)−T exactly as upper budget. Let D_i=qW_i−W_{i+1}; good horizontal E-edges charge at least two endpoints of lost forward extensions, D_i≥2H_i^good. Each good interlayer edge accounts for a counted geodesic, so good ball edges ≤Σ_i(W_i+H_i^good). Put b=cq^r−Σs≥0. Since W_t≥dΣs, jq^r−W_t≤db and telescoping q-weighted deficits gives Σ H_i^good≤db/2. W_i≤jq^(i−1). Thus good ball edges ≤jD J_r+db/2 where J_r=Σ_{i<r}q^i/D. Add d|R|. With y=1−q^r/D, F_c=(1+c/2)y−cJ_r≥y/2≥0 (y≥J_r), Asaka algebra gives
ξ:=η+|R|/D ≥ ζ/2+F_c + b/(cD)+ℓ+τ,
where ℓ=L_u/D and τ=T/(dD). Set ρ=η+ζ/2, so ℓ+τ+b/(cD)≤ρ. From source (5), s−p≤6e; good boundary count ≤d|V_r| gives 1−|V_r|/D≤ζ+cy+b/D+6ℓ≤6ξ. This is κ≤6ξ, where ξ≤η+ζ. Also S1 replacement jq^r−W_t≤db≤cρdD.

## 2. Balanced local estimates
Use LATERAL A_i as E-first reachable class at distance i, R_i inaccessible; m(x)=H-degree into A_{t−1}, equal to a'(x) on U, q_A'(x)=H-degree into reachable outer class used by LATERAL; slack s_H=J−m−q_A', J=Δ(H)≥j. Let B be endpoints of edges in U with both endpoints w,m∈[j/3,2j/3]. δ=w−j/2 on B. U_bad=#unbalanced E_U edges. Define A=1/c−1/2.

For each unbalanced edge one endpoint costs e≥α(c/6)²=c/[36(1−c/2)] (if low w, cover forces high w at other end; if high w, piecewise L monotonic past c/2; if m<c d/3 and s in window, e minimized when p=c/3 then s=c/3 by affine monotonicity). m>2j/3 implies w≥m. Count degrees ≤d at each costly endpoint. U_bad≤36Aℓ dD. On B, f linear, ≥1/6, δ²≤d² L(s)/α. Therefore Σδ²/(j²D)≤Aℓ, Σ(w−m)≤6ℓdD. The raw T degree slack term controls Σ_B(d−m−deg_H[U])≤6T; going to q_A' drops edges only if unbalanced, each with at most one B end. Hence Σ_B s_H≤(6τ+36Aℓ)dD. (J≤d.) Balanced sum Σ_bal(δ_x+δ_y)≥0 by cover, ≤dT/α via f linear.

Signed identity (SQRT_FREE B1):
(J−j/2)Σδ = Σ q_A'δ + Σδ² − Σ(w−m)δ + Σ s_H δ.
The first sum splits balanced internal edges (nonnegative ≤dT/α) plus unbalanced B incidences bounded in absolute value by jU_bad/6; |δ|≤j/6 applies to both other signed terms. Divide by J−j/2≥j/2. Thus Sδ:=|Σδ|/(jD)≤2[(A+1/c)τ+(A+(1+12A)/c)ℓ]. This is two-sided and does not introduce sqrtρ.

For LATERAL def(x)=w(x)−|S(x)|≥0, F2 yields def(x)+def(y)≤w(x)+w(y)−j on balanced edges. bal(x)≥j/3−s_H(x)−unb(x) (J≥j, m≤2j/3); multiply by def(x)≤2j/3 and move slack to RHS, without any minimum-degree assumption:
(j/3)Σ def≤dT/α+(2j/3)(Σ s_H+U_bad).
Using τ=T/(dD), 1/(αc²)=A gives Σ def/(jD)≤(3A+12/c)τ+(144A/c)ℓ.

Flip energy E_flip≤4Σ_bal(δ_x+δ_y)≤4dT/α. With D_trim=(1/2+h)d and h=.1, Λ=r²(D_trim−1)^(t−2)E_flip, b_B=|B|/D, normalized loss 2Λ/(j|B|²)≤8r²(1−c/2)(1/2+h)^(t−2)τ/b_B². Uses identical τ as deficit. D_trim−1≤(1/2+h)d. Note h_trim below is the Markov gap, not the degree cap.

## 3. Mass and count bounds
Ball radius r has ≤D+1 vertices, so |E_U|≥(1/2−η−1/D)dD, and balanced edge count ≥that−U_bad. Since 2|E_bal|≤(d−j/2)|B|−Σδ+Σ(w−m), using W(B)=(j/2)|B|+Σδ gives
W(B)/(dD)≥c/(2−c)[1−2η−2/D−(72A+6)ℓ−c Sδ]−c Sδ.
Choose cap c0=1−z0, A0=1/c0−1/2, u0=36A0, sτ=2(A0+1/c0), sℓ=2[A0+(1+12A0)/c0], s0=max(sτ,sℓ), kdef=max(3A0+12/c0,144A0/c0), K_Ω=max(2u0+6+2sℓ,2sτ).
Define Ω(v)=1−W(B)/(dD) (never use same name for coefficient). Then Ω(v)≤2ζ+2η+2/D+K_Ωρ. W_t≤jq^r≤jD gives W(A_t\B)/(dD)≤Ω(v). Also Σ_B m≥(1−Ω−6ρ)dD; |B|≥(2−2Ω−2s0ρ)D (use j≤d), |B|≤(2+2s0ρ)D. Set d2=Ω+6ρ, d3=2Ω+2s0ρ. LATERAL exact Dsum yields dbar=(jD−W(B)+Σ def)/(jD)≤Ω+kdefρ because W(B)≥0 and j≤d. This avoids old K_ω/K_S.
Markov trimming h_trim=h−z0/2>0, α_trim∈(0,1), Kz=A0/(α_trim h_trim)² + 6/[(1−α_trim)h_trim]; 1−e_trim≤2η+2/D+2u0ρ+2Kzρ. Rest of lower LATERAL uses κ≤6ξ and the normalized flip bound above.

## 4. Upper variance transfer
In LATERAL §4.4a, retain the weighted geodesic classification and multiplicity correction. The weight outside balanced B is ≤ΩdD, not old Kωε'. The weighted bad-path telescope W₂q^(t−2)+q Σ_{k≥2} q^(t−1−k)X_k≤jq^r+q cρdD using deficit jq^r−W_t≤cρdD; dividing by D yields ≤(1/d+ρ)d². Predecessor R_{t−1} term Σ_B w(x)r(x)≤(2j/3)d|R_{t−1}|≤(2/3)j d(d−j)q^(t−2), /D ≤(2/3)ζd². Consequently β_v≤[(2/3)ζ+Ω+ρ+1/d]d². Weighted σ uses the signed Sδ bound and δ²; weighted σ² uses (2/3)A0ρ. Lower intersection count uses Σ m≥(1−d2)dD and B upper cap; use original signed multiplicity correction η1 Z_S, η1=1/6. Triangles X1≤ρd²(d/q)^(t−2) by telescope. §4.4b uses exact identity and dbar as above. No old ε' scaling is being inherited.

## 5. Full-S averages and arithmetic point
Γ={v∈S:ζ≤z_Γ}, G_ok likewise ζ≤z_ok; set zΓ=zok=z0=.001, equal sets. Every barred local quantity averages over Γ divided by |S| (not conditional mean). Inherited global DS caps φ=|S\Γ|/|S|≤(K3/zΓ+K5t)η/(3−2η); ZΓ=Σ_Γζ/|S|≤(K3+K5t zΓ)η/(3−2η); Z_S≤(K3+K5t)η/(3−2η), 1/d≤2η. Mean ρ≤η+ZΓ/2, ξ≤η+ZΓ. Outside Γ charged κ≤1 to φ, and excluded triple variance and lower intersection count as in pinned LATERAL; multiplicity correction uses Z_S. s_max=3+λ_C from global max root, not a local sup. Keep main c0². At t=3 (r=2), η=1e−7, K3=132,K5=3000, h=.1, α_trim=.5, μ=.1, λ=.4:
d≥5e6, 2/D≤8e−14. A0<.502,u0<19,s0<16,kdef<73,K_Ω<75; φ<.004701,ZΓ<4.701e−6, ρbar<2.451e−6, ξbar<4.801e−6,Z_S<.000305. max root ζ≤1.01·2η(1−2η)^−2<2.1e−7, ρ0≤2.05e−7,Sδ0≤3.28e−6, Ω(vmax)<1.60e−5; λ_C≤2/d+2Sδ0+4Ω(vmax)/c0+1000tη<.000372, s_max<3.1. Pointwise ρ≤.0005001 gives b_min>1.9; h_trim=.0995 gives Kz<325.
Averages Ω<.000194,d2<.000209,d3<.000467,Sδ<.00003922,dbar<.000373,X1hat<.000002452. βhat≤(2/3)ZΓ+Ωbar+ρbar+2η<.000200; Â≤φ+d2+Sδ/2+2η+X1hat/2<.004932; σhat≤Sδ/2+A0ρbar+Z_S/6<.000072; σhat2≤(2/3)A0ρbar<.000000821.
V=(11/15)(2βhat+Â+σhat)+11σhat2+(φ+X1hat)/4<.005148<.0052. Comp≤[4(d3+2Sδ)+8dbar]/1.9<.0028. UB=4(1+λ)V+(1+1/λ)Comp<.03892. LB main .999²(1−.004701)/8>.124; trim/count loss <.00044, collision≤3.1(6ξbar+φ)/1.9²<.00407; normalized flip<.000007; NB/diagonal<.000001; LB>.1194 provided all transfer inputs are valid. Q independently replayed arithmetic and selected substitutions.

## 6. Explicit remaining review gates
Review the full source-adaptation identity and every definition-to-definition match (especially q_A', R_i, old DS and max-root upper-size use), not just arithmetic. Review weighted σ/σ² and lower count substitutions, trim and collision inequalities. Check every side condition, strict cap and exact rational evaluation at the single point before any claim. Written candidate only; no graph search, Lean, coefficient update, separate PR or merging. This one-file handoff is the only authorized repository change.