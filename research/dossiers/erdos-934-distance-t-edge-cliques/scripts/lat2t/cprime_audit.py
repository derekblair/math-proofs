# Exact audits of COND_2T3_PACKET (Theorem C') App. A.2 (block-diagonal Pi in reverse Lemma 6.1, Y'_low, cut),
# A.5 (the E sum-nu bracket: every counting step and the assembled inequality, before normalisation) and
# A.6 (6.3(1) pointwise, exact delta_b identity, two-case split, Hoelder per edge and averaged over edges).
# Combinatorics exact (int/Fraction); spectral parts (lambda_2, Pi, sigma_2, u_1) float64 with 1e-7 relative slack.
import sys, os, random, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, '/workspace/hp_934_pr/research/dossiers/erdos-934-distance-t-edge-cliques/scripts/lat2t')
import lemma51_audit as A51
LA = A51.LA; g = A51.g
import numpy as np
from fractions import Fraction as Fr
cnt = {}; worst = {}; stat = {}
def ok(n, c, info=''):
    cnt[n] = cnt.get(n, 0) + 1
    if not c: raise AssertionError(f'{n} VIOLATED {info}')
def ratio(n, l, r):
    if r > 1e-6: worst[n] = max(worst.get(n, 0), float(l)/float(r))
def st(k, v=1): stat[k] = stat.get(k, 0) + v
def comps(nodes, adjL):
    seen = set(); out = []
    for s in nodes:
        if s in seen: continue
        stck = [s]; seen.add(s); c = []
        while stck:
            a = stck.pop(); c.append(a)
            for b in adjL[a]:
                if b not in seen: seen.add(b); stck.append(b)
        out.append(sorted(c))
    return out
class Root:
    """root v: U, j, B (balanced, eta1=1/6), signs f_x in {+-1}^U, L, trimming L_1 at eta0, components."""
    def __init__(s, I, v, eta0):
        s.v = v; F = I.fr(v); s.F = F; s.U = sorted(I.Hadj[v]); s.j = F['j']; t = I.t; dist = I.dist
        s.B = A51.balB(F, I.E, s.j, Fr(1, 6))
        s.S = {x: frozenset(u for u in s.U if dist[u][x] == t-1) for x in s.B}
        s.f = {x: np.array([1 if u in s.S[x] else -1 for u in s.U], dtype=np.int64) for x in s.B}
        s.w = F['w']; s.m = F['m']
        s.adjL = {a: [b for b in I.Hadj[a] if b in s.B] for a in s.B}
        s.Z0 = {x for x in s.B if s.m[x] < (Fr(1, 2) - eta0)*I.Delta}
        s.V1 = sorted(s.B - s.Z0)
        s.adjL1 = {a: [b for b in s.adjL[a] if b not in s.Z0] for a in s.V1}
        s.comps = comps(s.V1, s.adjL1); s.cid = {x: i for i, K in enumerate(s.comps) for x in K}
        s.Ef = sum(4*len(s.S[x] & s.S[y]) for x in s.B for y in s.adjL[x] if x < y)          # E_flip over E(L)
class Inst:
    def __init__(I, adj, E, t):
        I.adj = adj; I.E = [tuple(e) for e in E]; I.t = t; I.n = len(adj); I.Delta = max(len(a) for a in adj)
        I.Hadj = [set() for _ in adj]
        for a, b in I.E: I.Hadj[a].add(b); I.Hadj[b].add(a)
        I.S = [x for x in range(I.n) if I.Hadj[x]]; I.J = max(len(I.Hadj[x]) for x in I.S) if I.S else 0
        I.dist = {x: g.bfs(adj, [x]) for x in range(I.n)}; I.Fc = {}; I.Rc = {}
    def fr(I, v):
        if v not in I.Fc: I.Fc[v] = LA.frame(I.adj, I.Hadj, I.dist, v, I.t, I.J)
        return I.Fc[v]
    def root(I, v, eta0):
        k = (v, eta0)
        if k not in I.Rc: I.Rc[k] = Root(I, v, eta0)
        return I.Rc[k]
# ------------------------------------------------------------------------------------------- A.2
def audit_A2(I, P, R):
    """pieces = components of L_1(P), Pi-root R (block-diagonal over components of L_1(R)).
    Lemma 6.1 in orientation (P,R); with (P,R)=(u,v0) it is the reverse step of Theorem C'. All ordered pairs are visited."""
    t, dist, Delta = I.t, I.dist, I.Delta; jr = R.j
    if not P.V1 or not R.V1: return
    deg1 = {a: len(R.adjL1[a]) for a in R.V1}; Wr = R.U
    res = {}; lam_min = None; Qtot = 0; Etot = 0.0
    for K in R.comps:
        if len(K) < 2: continue
        idx = {a: i for i, a in enumerate(K)}; A = np.zeros((len(K), len(K)))
        for a in K:
            for b in R.adjL1[a]: A[idx[a], idx[b]] = 1
        d = np.array([deg1[a] for a in K], float); di = 1/np.sqrt(d); Mx = np.eye(len(K)) + di[:, None]*A*di[None, :]
        ev, V = np.linalg.eigh(Mx); lam2 = ev[1]
        lam_min = lam2 if lam_min is None else min(lam_min, lam2)
        p = V[:, 0]
        for wi_, w in enumerate(Wr):
            gw = np.array([R.f[a][wi_] for a in K], float); h = np.sqrt(d)*gw
            r_ = h - p*(p @ h); res[(w, K[0])] = r_
            Q = sum(int((R.f[a][wi_] + R.f[b][wi_])**2) for a in K for b in R.adjL1[a] if a < b)
            ok('A2_rayleigh', abs(h @ (Mx @ h) - Q) <= 1e-7*(1 + Q))
            if lam2 > 1e-9: ok('A2_gap', float(r_ @ r_) <= Q/lam2*(1 + 1e-7) + 1e-9)
            Qtot += Q; Etot += float(r_ @ r_)
    ok('A2_QK<=Eflip', Qtot <= R.Ef)
    ok('A2_L4.1', R.Ef <= 4*sum(R.w[x] + R.w[y] - jr for x in R.B for y in R.adjL[x] if x < y))
    if lam_min is not None and lam_min > 1e-9: ok('A2_Esum<=Eflip/lam', Etot <= R.Ef/lam_min*(1 + 1e-7) + 1e-9)
    sR = R.F['s']; Aps = R.F['Aps']
    unb = {y: sum(1 for z in I.Hadj[y] if z in Aps and z not in R.B) for y in R.B}
    nz0 = {y: sum(1 for z in R.adjL[y] if z in R.Z0) for y in R.B}
    for y in R.V1: ok('A2_deg1_lb', 3*deg1[y] >= jr - 3*(sR[y] + unb[y] + nz0[y]))
    Ylow = {y for y in R.V1 if 4*deg1[y] < jr}
    ok('A2_Ylow', len(Ylow)*jr <= 24*sum(sR[y] + unb[y] for y in R.B) + 24*sum(nz0.values()))
    u = R.v; Nt1 = {x for x in P.B if dist[u][x] == t-1}
    Wu = [w for w in R.U if w != P.v]
    if not Wu: return
    fib = {}
    for x in Nt1:
        hits = [w for w in Wu if dist[w][x] == t-2]
        if len(hits) == 1: fib[x] = hits[0]
    lhs3 = 0.0; M = 0; cut = 0; Esum = 0.0; dd = Fr(0); Xtot = len(Nt1); Ytot = 0; smax = 0; maxsig = 0.0
    for K in P.comps:
        Ks = set(K); Xi = [x for x in K if x in Nt1]
        Yi = [y for y in K if y not in Nt1 and y in R.B and y not in R.Z0 and y not in Ylow]
        if not Xi or not Yi: continue
        si = len({R.cid[y] for y in Yi}); smax = max(smax, si)
        xi = {x: i for i, x in enumerate(Xi)}; wpos = {w: i for i, w in enumerate(Wu)}
        Bm = np.zeros((len(Yi), len(Xi))); Sm = np.zeros((len(Yi), len(Wu))); Mm = np.zeros((len(Yi), len(Wu))); Mi_g = 0; cuti = 0
        for a, y in enumerate(Yi):
            used = set()
            for x in P.adjL[y]:
                if x in xi and x in fib and fib[x] not in used: used.add(fib[x]); Bm[a, xi[x]] = 1; Mm[a, wpos[fib[x]]] = 1
                if x in Nt1 and x not in Ks: cuti += 1
                if x not in Ks: ok('A2_cut_in_Z0', x in P.Z0)
            Sy = R.S[y]; ok('A2_v0notinSu', P.v not in Sy)
            for w in Sy: Sm[a, wpos[w]] = 1
            hitg = {fib[x] for x in P.adjL[y] if x in fib}
            Mi_g += len([w for w in Sy if w not in hitg])
        ok('A2_0<=M<=S', np.all(Mm <= Sm)); Mi = int(np.sum(Sm - Mm)); ok('A2_Mi<=glob+cut', Mi <= Mi_g + cuti)
        U_, sv, Vt = np.linalg.svd(Bm); s2 = sv[1] if len(sv) > 1 else 0.0; u1 = np.abs(U_[:, 0])
        Ei = 0.0
        for w in Wu:
            for y in Yi:
                K_R = R.comps[R.cid[y]]
                if len(K_R) >= 2: Ei += float(res[(w, K_R[0])][K_R.index(y)]**2)
        P1S = np.outer(u1, u1 @ Sm); lhs1 = float(np.sum((Sm - P1S)**2))
        rhs1 = 2*math.sqrt(2)*s2*math.sqrt((si + 1)*len(Xi)*len(Yi)) + 2*Mi + Ei/jr
        ok('A2_6.1(1)_blockPi', lhs1 <= rhs1*(1 + 1e-7) + 1e-9, (lhs1, rhs1)); ratio('A2_6.1(1)', lhs1, rhs1)
        Fi = 2*Sm - 1; lhs3 += float(np.sum((Fi - Fi.mean(axis=0))**2))
        M += Mi_g; cut += cuti; Esum += Ei; Ytot += len(Yi); maxsig = max(maxsig, s2)
        dd += sum((R.w[y] - Fr(jr, 2))**2 + (R.w[y] - len(R.S[y]))**2 for y in Yi)
        st('A2_pieces'); st('A2_s_i>1', int(si > 1))
    if Ytot:
        ok('A2_cut<=Delta|Z0|', cut <= Delta*len(P.Z0))
        rhs3 = 64*math.sqrt(2)*maxsig*math.sqrt((smax + 1)*Xtot*Ytot) + 64*M + 64*cut + 32*Esum/jr + 32*float(dd)/jr
        ok('A2_6.1(3)_blockPi', lhs3 <= rhs3*(1 + 1e-7) + 1e-9, (lhs3, rhs3)); ratio('A2_6.1(3)', lhs3, rhs3)
        if lam_min is not None and lam_min > 1e-9: ok('A2_Esum_pinned', Esum <= R.Ef/lam_min*(1 + 1e-7) + 1e-9)
# ------------------------------------------------------------------------------------------- A.5, A.6
def audit_A56(I, V0, Uu, rows):
    t, dist, Delta, J = I.t, I.dist, I.Delta, I.J; j = V0.j; u = Uu.v; U = V0.U; ui = U.index(u)
    F0 = V0.F; B0 = V0.B
    if not B0 or not Uu.V1: return
    A1 = {z for z in F0['At1'] if F0['w'][z] == 1}
    pi = {z: [w for w in U if dist[w][z] == t-2][0] for z in A1}
    Nt1u = {x for x in range(I.n) if dist[u][x] == t-1}
    X = sorted(x for x in B0 if x in Nt1u); Y = sorted(x for x in B0 if x not in Nt1u); Yset = set(Y)
    if not X: return
    Zu = {z for z in Uu.B if dist[V0.v][z] == t-1}; Du = Delta**(t-1) - len(Zu)
    keep = {}; Ch1 = {}; edel = {}
    for x in B0:
        for z in sorted(I.Hadj[x]):
            if z in A1 and (x, pi[z]) not in keep: keep[(x, pi[z])] = z; Ch1.setdefault(z, []).append(x)
    for z in A1: edel[z] = sum(1 for x in I.Hadj[z] if x in B0) - len(Ch1.get(z, []))
    miss = {}
    for x in B0:
        mi = (F0['w'][x] - F0['m'][x]) + sum(1 for z in I.Hadj[x] if z in F0['At1'] and F0['w'][z] >= 2)
        miss[x] = mi; aw = {pi[z] for z in I.Hadj[x] if z in A1}
        ok('A5_S1_retained', len(aw) >= len(V0.S[x]) - mi); ok('A5_def>=0', F0['w'][x] - len(V0.S[x]) >= 0)
        ok('A5_S1_aw_in_S', aw <= V0.S[x])
    dl2 = sum((F0['w'][x] - Fr(j, 2))**2 for x in B0)
    SX = sum(len(V0.S[x]) for x in X); defX = sum(F0['w'][x] - len(V0.S[x]) for x in X)
    sdX = sum(F0['w'][x] - Fr(j, 2) for x in X); ok('A5_CS_delta', sdX >= 0 or sdX*sdX <= len(X)*dl2)
    ok('A5_SX_identity', SX == Fr(j, 2)*len(X) + sdX - defX)
    ok('A5_S2', len(A1 - Uu.B) <= Du)
    Ylow0 = {y for y in V0.V1 if 4*len(V0.adjL1[y]) < j}
    Rp_u = set(Uu.Z0)                     # small instances: every L1(u)-component is a piece, so R'(u) = Z0(u)
    excl_set = (Yset - (Uu.B & set(V0.V1))) | (Ylow0 & Yset)
    pieces = []
    for K in Uu.comps:
        Ks = set(K); Ystar = [y for y in K if y in Yset and y not in excl_set]
        if Ystar: s_ = sum(V0.f[y] for y in Ystar); h = np.where(s_ > 0, -1, 1).astype(np.int64)
        else: h = np.ones(j, dtype=np.int64)
        h[ui] = 1; Q = frozenset(U[i] for i in range(j) if h[i] == -1)
        pieces.append((Ks, Ystar, h, Q))
    phiu = {}; gz = {}
    for z in A1:
        Ch = [x for x in I.Hadj[z] if x in B0]; gz[z] = J - len(Ch); phiu[z] = sum(1 if x in Nt1u else -1 for x in Ch)
    retained_from_X = sum(1 for (x, w), z in keep.items() if x in Nt1u)
    zX = {}
    for (x, w), z in keep.items():
        if x in Nt1u: zX[z] = zX.get(z, 0) + 1
    zpiece = {}
    for b, (Ks, Ystar, h, Q) in enumerate(pieces):
        for z in Ks:
            if z in A1 and z in Zu: zpiece[z] = b
    lost = dict(i=0, ii=0, iii=0, iv=0); totE = 0
    for z, cX in zX.items():
        ChX1 = [x for x in Ch1.get(z, []) if x in Nt1u]; ChY1 = [y for y in Ch1.get(z, []) if y not in Nt1u]
        ok('A5_cX', cX == len(ChX1))
        if z not in Uu.B: lost['i'] += cX; continue
        if z not in zpiece: lost['ii'] += cX; ok('A5_ii_in_Rp', z in Rp_u); continue
        b = zpiece[z]; Ks, Ystar, h, Q = pieces[b]; Ys = set(Ystar)
        nYs = sum(1 for y in ChY1 if y in Ys); exclz = len(ChY1) - nYs
        ok('A5_S4_X', 2*len(ChX1) >= J - gz[z] - abs(phiu[z]) - 2*edel[z])
        ok('A5_S4_Y', 2*nYs >= J - gz[z] - abs(phiu[z]) - 2*edel[z] - 2*exclz)
        ok('A5_excl_children', all((y in excl_set) or (y in Ys) or (y not in Uu.B) or (y in Uu.Z0) for y in ChY1))
        if (pi[z] in Q) and 4*len(ChX1) >= Delta: totE += cX; continue
        if pi[z] not in Q and 4*nYs >= Delta: lost['iii'] += cX; continue
        lost['iv'] += cX
    iii_rhs = 0
    for b, (Ks, Ystar, h, Q) in enumerate(pieces):
        Ys = set(Ystar)
        zs = [z for z in zpiece if zpiece[z] == b and pi[z] not in Q and 4*sum(1 for y in Ch1.get(z, []) if y in Ys) >= Delta]
        sq = sum(len(V0.S[y] - Q) for y in Ystar); fh = sum(int(np.sum((V0.f[y] + h)**2)) for y in Ystar)
        ok('A5_S3_SminusQ', 4*sq <= fh); ok('A5_S3_children', sum(sum(1 for y in Ch1.get(z, []) if y in Ys) for z in zs) <= sq)
        ok('A5_S3_Delta#z', Delta*len(zs) <= 4*sum(sum(1 for y in Ch1.get(z, []) if y in Ys) for z in zs))
        iii_rhs += fh
    ok('A5_iii', lost['iii'] <= iii_rhs)
    ok('A5_retained_split', retained_from_X == totE + sum(lost.values()))
    # assembled chain with steps (i)-(iii) bounded as in A.5 and (iv) at its actual value (non-vacuous on small graphs)
    lb0 = Fr(j, 2)*len(X) + sdX - defX - sum(miss[x] for x in X) - Delta*len(A1 - Uu.B) - Delta*len(Rp_u) - iii_rhs - lost['iv']
    ok('A5_chain_i-iii', totE >= lb0, (totE, float(lb0))); st('A5_chain_nontrivial', int(lb0 > 0))
    ok('A5_i', lost['i'] <= Delta*len(A1 - Uu.B)); ok('A5_ii', lost['ii'] <= Delta*len(Rp_u))
    ok('A5_S1_sum', retained_from_X >= SX - sum(miss[x] for x in X))
    if 4*J >= 3*Delta:
        Zuu = [z for z in A1 if z in Uu.B]
        sg = sum(gz[z] for z in Zuu); sphi2 = sum(Fr(phiu[z]**2, Delta) for z in Zuu); se = sum(edel[z] for z in Zuu)
        # excl(z) counts children y of z (truncated) outside Y'*_b: y in excl_set, or y in Z0(u) (R'(u)), or y outside B(u)
        sexcl = sum(1 for z in Zuu for y in Ch1.get(z, []) if y in Yset and (y in excl_set or y in Uu.Z0 or y not in Uu.B))
        sexcl_bd = Delta*len(excl_set | (Uu.Z0 & Yset))
        ok('A5_excl<=Delta|Yex|', sexcl <= sexcl_bd)
        Mk = 19*sg + 292*sphi2 + 38*se + 32*sexcl
        ok('A5_iv_markov', lost['iv'] <= Mk, (lost['iv'], Mk)); st('A5_iv_checked'); ratio('A5_iv/Markov', lost['iv'], Mk)
        ok('A5_edel<=exc', se <= sum(F0['w'][x] - len(V0.S[x]) + miss[x] for x in B0))
        lb = Fr(j, 2)*len(X) + sdX - defX - sum(miss[x] for x in X) - Delta*len(A1 - Uu.B) - Delta*len(Rp_u) - iii_rhs - Mk
        ok('A5_assembled', totE >= lb, (totE, float(lb))); st('A5_assembled_nontrivial', int(lb > 0))
    else: st('A5_iv_skipped_J<3D/4')
    nX = len(X); A_ = 0.0; B_ = 0.0; XG = 0.0; r_ = len(pieces)
    for b, (Ks, Ystar, h, Q) in enumerate(pieces):
        Zg = [z for z in zpiece if zpiece[z] == b and pi[z] in Q and 4*len([x for x in Ch1.get(z, []) if x in Nt1u]) >= Delta]
        nb = {x: 0 for x in X}
        for z in Zg:
            for x in Ch1.get(z, []):
                if x in Nt1u: nb[x] += 1
        Eb = sum(nb.values())
        if Eb == 0: continue
        tb = {x: Fr(int(h @ V0.f[x]), j) for x in X}; mu = sum(tb[x]**2 for x in X)/nX
        db = sum(nb[x]*(1 - tb[x]) for x in X)/Eb
        rho = {x: max(Fr(0), Fr(len(V0.S[x]) - Fr(j, 2), 2) + Fr(len(Q) - Fr(j, 2), 2)) for x in X}
        deff = db + Fr(4, j*Eb)*sum(nb[x]*rho[x] for x in X); nu = Fr(Eb, j*nX)
        for x in X:
            ok('A6_nb<=SQ', nb[x] <= len(V0.S[x] & Q))
            ok('A6_SQ_expand', len(V0.S[x] & Q) <= Fr(j, 4)*(1 - tb[x]) + rho[x])
        ChY = [(z, y) for z in Zg for y in Ch1.get(z, []) if y not in Nt1u]
        phi1 = lambda z: sum(V0.f[x] for x in Ch1.get(z, []))
        idr = sum(len([x for x in Ch1.get(z, []) if x in Nt1u]) - len([y for y in Ch1.get(z, []) if y not in Nt1u]) for z in Zg) \
              + Fr(sum(int(np.sum((V0.f[y] + h)**2)) for z, y in ChY), 2*j) - Fr(sum(int(h @ phi1(z)) for z in Zg), j)
        ok('A6_identity', db*Eb == idr)
        EY = len(ChY); T1 = Fr(sum(abs(phiu[z]) for z in Zg), Eb); T5 = Fr(2*sum(edel[z] for z in Zg), Eb)
        T2 = Fr(sum(int(np.sum((V0.f[y] + h)**2)) for z, y in ChY), 2*j*Eb)
        R2 = Fr(4, j*Eb)*sum(abs(F0['w'][y] - Fr(j, 2)) for z, y in ChY)
        qterm = Fr(2, j)*max(Fr(0), len(Q) - Fr(j, 2))
        if 2*EY < Eb: ok('A6_case1', 2*(T1 + T5/2) > 1)
        else: ok('A6_case2', qterm <= 2*T2 + R2)
        if db <= Fr(1, 2): ok('A6_6.3(1)', nu <= mu*deff, (float(nu), float(mu*deff))); ratio('A6_6.3(1)', nu, mu*deff); XG += float(nu)
        else: ok('A6_notG', nu <= 4*nu*deff**2)
        A_ += float(nu*mu); B_ += float(nu*deff**2); st('A6_pieces_Eb>0')
    if r_:
        ok('A6_holder_edge', XG <= r_**0.4*A_**0.4*B_**0.2*(1 + 1e-9) + 1e-12)
        rows.append((XG, A_, B_, r_))
def audit(adj, E, t, roots=None, seed=0, etas=(Fr(1, 4), Fr(1, 2))):
    I = Inst(adj, E, t)
    if len(I.S) < 3: return 0
    RS = I.S if roots is None else random.Random(seed).sample(I.S, min(roots, len(I.S)))
    for eta0 in etas:
        rows = []
        for v0 in RS:
            V0 = I.root(v0, eta0)
            if not V0.B: continue
            for u in sorted(I.Hadj[v0]):
                Uu = I.root(u, eta0)
                if not Uu.B: continue
                audit_A2(I, V0, Uu); audit_A56(I, V0, Uu, rows)
        if rows:
            m = len(rows); EX = sum(r[0] for r in rows)/m; EA = sum(r[1] for r in rows)/m; EB = sum(r[2] for r in rows)/m; R = max(r[3] for r in rows)
            ok('A6_holder_avg', EX <= R**0.4*EA**0.4*EB**0.2*(1 + 1e-9) + 1e-12)
    return 1
def run(seed, Nr, t):
    rng = random.Random(seed); fam = LA.fams(t); inst = 0
    for nm, adj in fam: inst += audit(adj, list(g.edges_of(adj)), t, roots=(6 if len(adj) > 45 else None), seed=seed)
    for it in range(Nr):
        if rng.random() < 0.5:
            nm, adj = rng.choice(fam); H = [e for e in g.edges_of(adj) if rng.random() < rng.choice([0.7, 0.9, 0.97])]
        else:
            adj = LA.rand_graph(rng.randint(10, 36), rng.randint(3, 6), rng.uniform(.3, .95), rng); H = max((LA.greedy_clique(adj, t, rng) for _ in range(4)), key=len)
        if len(H) < 3: continue
        inst += audit(adj, H, t, roots=(5 if len(adj) > 45 else None), seed=seed + it)
    return inst
if __name__ == '__main__':
    seed, Nr, t = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    inst = run(seed, Nr, t)
    print('C-prime A.2/A.5/A.6 audit t', t, 'seed', seed, 'instances', inst, 'checks', sum(cnt.values()), 'NO VIOLATION')
    print('worst lhs/rhs:', {k: round(v, 4) for k, v in worst.items()}); print('stats:', stat); print(sorted(cnt.items()))
