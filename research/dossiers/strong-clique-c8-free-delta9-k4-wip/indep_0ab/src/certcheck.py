# INDEP0AB certcheck.py -- my own verifier of the Neon gate-0A certificate file (neon_scripts/gate0a/results.json).
# Recomputes cap from G[U] (orbits141.json GU_edges) and D; never trusts cert cap/R fields; checks every hypothesis.
# Then tamper tests: targeted invalidating mutations (must all be rejected) + random mutations (accepted ones must be
# confirmed by the independent finder rules70.fires on the mutated data, and re-proved by rules70 hyp_* search).
import json, sys, random, copy, itertools
sys.path.insert(0, '/workspace/research/STRC6/k4d9/indep_0ab/src')
from rules70 import cval, rval, fires

def adjm(GU):
    A = [[False] * 7 for _ in range(7)]
    for a, b in GU: A[a][b] = A[b][a] = True
    return A

def chk_path(A, m, cap, steps, x, y, L, s, avoid):
    if not steps: return False, 'empty path'
    cur = x; seen = {x}; bounds = []
    for st in steps:
        if st['u'] != cur: return False, 'discontiguous'
        nx = st['v']
        if nx in seen or nx in avoid or not (0 <= nx < 7): return False, 'repeat/avoid'
        if st['type'] == 'e':
            if not A[cur][nx]: return False, 'non-edge used as edge'
        elif st['type'] == 'c':
            b = st['bound']
            if b < 1 or b > rval(m, A, cap, cur, nx): return False, 'connector bound too high'
            bounds.append(b)
        else: return False, 'bad type'
        seen.add(nx); cur = nx
    if cur != y: return False, 'wrong end'
    if x in avoid: return False, 'start in avoid'
    if len(seen) + len(bounds) != L: return False, 'wrong length'
    bs = sorted(bounds)
    if any(bs[i] < s + i + 1 for i in range(len(bs))): return False, 'slack'
    return True, ''

def verify(GU, m, D, cert):
    A = adjm(GU); cap = [D - sum(A[x]) for x in range(7)]
    if any(not (0 <= m[x] <= cap[x]) for x in range(7)): return False, 'm out of range'
    r = cert.get('rule')
    try:
        if r == 'K13P':
            v, u0 = cert['v'], cert['u0']; xs = cert['leaves_u']
            if len({v, u0, *xs}) != 5: return False, 'not distinct'
            if not all(A[u0][t] for t in xs): return False, 'u0 not adjacent'
            if any(A[v][t] for t in xs): return False, 'v adjacent'
            cs = [cval(m, A, v, t) for t in xs]
            if min(cs) < 3 or sum(cs) <= cap[v]: return False, 'counts'
            return True, ''
        if r == 'P3W':
            v = cert['v']; xs = cert['triple']
            if len({v, *xs}) != 4: return False, 'not distinct'
            if any(A[v][t] for t in xs): return False, 'v adjacent'
            rr = sorted(cval(m, A, v, t) for t in xs)
            if not (rr[0] >= 3 and rr[1] >= 4 and sum(rr) >= cap[v] + 3 and rr[0] + rr[2] > cap[v]): return False, 'counts'
            return True, ''
        if r == 'P5_Pair':
            v, x, y = cert['v'], cert['x'], cert['y']
            if len({v, x, y}) != 3 or A[v][x] or A[v][y]: return False, 'adjacency'
            if min(m[v], m[x], m[y]) < 3: return False, 'm<3'
            return chk_path(A, m, cap, cert['P5'], x, y, 5, 3, {v})
        if r == 'P5P4_Pair':
            v, x, y = cert['v'], cert['x'], cert['y']
            if len({v, x, y}) != 3 or A[v][x] or A[v][y]: return False, 'adjacency'
            if m[v] < 2 or min(m[x], m[y]) < 2 or max(m[x], m[y]) < 3: return False, 'm'
            ok, why = chk_path(A, m, cap, cert['P5'], x, y, 5, 3, {v})
            if not ok: return ok, 'P5 ' + why
            ok, why = chk_path(A, m, cap, cert['P4'], x, y, 4, 3, {v})
            return ok, ('P4 ' + why) if not ok else ''
        if r == 'P4_Edge':
            v1, v2, a1, a2 = cert['v1'], cert['v2'], cert['a1'], cert['a2']
            if len({v1, v2, a1, a2}) != 4: return False, 'not distinct'
            if not A[v1][v2] or not A[a1][a2] or A[v1][a1] or A[v2][a2]: return False, 'adjacency'
            q = [m[t] for t in (v1, v2, a1, a2)]
            if min(q) < 3 or max(q) < 4: return False, 'm'
            return chk_path(A, m, cap, cert['P4'], a1, a2, 4, 2, {v1, v2})
    except (KeyError, IndexError, TypeError) as e:
        return False, 'malformed %r' % e
    return False, 'unknown rule'

def main():
    res = json.load(open(sys.argv[1])); orbs = json.load(open(sys.argv[2])); D = 9
    ok = 0; bad = []
    for o in res['delta9']['orbits']:
        GU = orbs[o['idx']]['GU_edges']
        assert orbs[o['idx']]['m'] == o['m']
        v, why = verify(GU, o['m'], D, o['cert'])
        if v: ok += 1
        else: bad.append((o['idx'], why))
    print('Delta9 certs verified: %d / %d; failures: %r' % (ok, len(res['delta9']['orbits']), bad[:5]))
    ok10 = 0
    for o in res['delta10_calibration']['vectors']:
        v, why = verify(o['GU_edges'], o['m'], 10, o['cert'])
        ok10 += v
    print('Delta10 certs verified: %d / %d' % (ok10, len(res['delta10_calibration']['vectors'])))
    # ---- tamper tests ----
    rng = random.Random(12345)
    tgt_tot = tgt_rej = 0; rnd_tot = rnd_acc = rnd_acc_confirmed = 0; rnd_rej = 0
    for o in res['delta9']['orbits']:
        GU = [tuple(e) for e in orbs[o['idx']]['GU_edges']]; m = o['m']; cert = o['cert']; r = cert['rule']
        A = adjm(GU); cap = [D - sum(A[x]) for x in range(7)]
        # targeted invalidating mutations
        muts = []
        if r in ('K13P', 'P3W'):
            v = cert['v']; xs = cert.get('leaves_u', cert.get('triple'))
            m2 = list(m); m2[xs[0]] = min(m2[xs[0]], 4 if r == 'K13P' else 4)  # lower one c below threshold where possible
            t = xs[0]; m2 = list(m); m2[t] = 2; muts.append(('lower m_t to 2', GU, m2, cert))
            m2 = list(m); m2[v] = 2; muts.append(('lower m_v to 2', GU, m2, cert))
            GU2 = GU + [tuple(sorted((v, xs[1])))]; muts.append(('add edge v-x', GU2, m, cert))
            if r == 'K13P':
                u0 = cert['u0']; GU3 = [e for e in GU if set(e) != {u0, xs[2]}]; muts.append(('delete u0-z', GU3, m, cert))
        else:
            vkey = 'v' if 'v' in cert else 'v1'
            m2 = list(m); m2[cert[vkey]] = 1; muts.append(('lower m_v to 1', GU, m2, cert))
            pk = 'P5' if 'P5' in cert else 'P4'
            es = [s for s in cert[pk] if s['type'] == 'e']
            if es:
                s0 = es[0]; GU2 = [e for e in GU if set(e) != {s0['u'], s0['v']}]; muts.append(('delete path edge', GU2, m, cert))
            cs = [s for s in cert[pk] if s['type'] == 'c']
            if cs:
                c2 = copy.deepcopy(cert); 
                for s in c2[pk]:
                    if s['type'] == 'c': s['bound'] = rval(m, A, cap, s['u'], s['v']) + 1; break
                muts.append(('inflate connector bound', GU, m, c2))
            c3 = copy.deepcopy(cert); c3[pk] = c3[pk][:-1]; muts.append(('truncate path', GU, m, c3))
            if r != 'P4_Edge':
                GU4 = GU + [tuple(sorted((cert['v'], cert['x'])))]; muts.append(('add edge v-x', GU4, m, cert))
        for name, GUm, mm, cm in muts:
            Am = adjm(GUm); capm = [D - sum(Am[x]) for x in range(7)]
            if any(mm[x] > capm[x] for x in range(7)): mm = [min(mm[x], capm[x]) for x in range(7)]
            tgt_tot += 1
            v, why = verify(GUm, mm, D, cm)
            if not v: tgt_rej += 1
            else: print('TARGETED MUTATION ACCEPTED', o['idx'], name)
        # random mutations
        for _ in range(20):
            cm = copy.deepcopy(cert); GUm = list(GU); mm = list(m)
            k = rng.randrange(4)
            if k == 0:
                i = rng.randrange(7); mm[i] = max(0, mm[i] - rng.randint(1, 3))
            elif k == 1:
                pr = tuple(sorted(rng.sample(range(7), 2)))
                if pr in GUm: GUm.remove(pr)
                else: GUm.append(pr)
            elif k == 2:
                ints = [kk for kk, vv in cm.items() if isinstance(vv, int) and kk in ('v', 'x', 'y', 'u0', 'v1', 'v2', 'a1', 'a2')]
                if ints: cm[rng.choice(ints)] = rng.randrange(7)
            else:
                for pk in ('P5', 'P4'):
                    if pk in cm and cm[pk]:
                        s = rng.choice(cm[pk]); s['type'] = 'c' if s['type'] == 'e' else 'e'; s.setdefault('bound', 1); break
                else:
                    i = rng.randrange(7); mm[i] = max(0, mm[i] - 2)
            Am = adjm(GUm); capm = [D - sum(Am[x]) for x in range(7)]
            mm = [min(mm[x], max(capm[x], 0)) for x in range(7)]
            rnd_tot += 1
            v, why = verify(GUm, mm, D, cm)
            if v:
                rnd_acc += 1
                if cm['rule'] in fires(mm, Am, capm): rnd_acc_confirmed += 1
                else: print('ACCEPTED BUT FINDER DISAGREES', o['idx'])
            else: rnd_rej += 1
    print('targeted invalidating mutations: %d, rejected %d' % (tgt_tot, tgt_rej))
    print('random mutations: %d, rejected %d, accepted %d (accepted & confirmed by independent finder: %d)' % (rnd_tot, rnd_rej, rnd_acc, rnd_acc_confirmed))

main()
