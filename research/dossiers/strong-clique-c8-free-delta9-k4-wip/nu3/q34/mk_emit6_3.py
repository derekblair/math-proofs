# builds emit6_3.py from emitB13.py (prefix: context + helpers) + R6/R7 tail (native, Neon review pending)
src = open('emitB13.py').read()
i = src.index("    def treeX(rest, asg):"); assert i > 0
pre = src[:i]
assert 'CUT = int(os.environ.get' in pre
pre = pre.replace("FR = int(sys.argv[2]) if len(sys.argv) > 2 else 0; TO = int(sys.argv[3]) if len(sys.argv) > 3 else len(V)",
                  "IDXS = [int(x) for x in sys.argv[2].split(',')]")
assert 'IDXS' in pre
pre = pre.replace('"""emitB13.py (NU=3 port', '"""emit6_3.py: CertX + R6 + R7 certificates for CertX-open (3,4) vectors (K4D9U3, NU=3; generated from emitB13.py\nby mk_emit6_3.py). Usage: VFILE=.. PFX=.. emit6_3.py OUTSRC IDX1,IDX2,..  -> PFX_r6mods_<IDXS>.txt, PFX_r6index_<IDXS>.json.\nR6 leaves (.r6: r6all false with self-conflict witnesses witK), R7 leaves (.c8 i: known 8-cycle wlK[i] on U+Q).\nBase: emitB13.py (NU=3 port', 1)
tail = r'''    adjL = {a0: [b0 for b0 in range(q) if any((e0 == (a0, b0) or e0 == (b0, a0)) for e0 in cq)] for a0 in range(q)}
    def paths(a0, n):
        if n == 0:
            yield [a0]; return
        for p in paths(a0, n - 1):
            for b0 in adjL[p[-1]]:
                if b0 not in p: yield p + [b0]
    witc = {}
    def wit(S):
        if S in witc: return witc[S]
        vs = [x for x in range(q) if mem(S, x)]; res = None
        for n1 in range(5):
            for a0 in vs:
                for P1 in paths(a0, n1):
                    if not mem(S, P1[-1]): continue
                    for b0 in vs:
                        if b0 in P1: continue
                        for P2 in paths(b0, 4 - n1):
                            if mem(S, P2[-1]) and not set(P1) & set(P2):
                                res = (S, P1, P2); break
                        if res: break
                    if res: break
                if res: break
            if res: break
        witc[S] = res; return res
    def cap6(asg, S):
        if wit(S): return 1
        if S == 0: return 1000
        xs = [nsub(nsub(9, popc(c.lookup(asg, b0))), c.degQ[b0]) for b0 in range(q) if mem(S, b0)]
        return min(xs) if xs else 0
    def r6all(asg): return all(nsub(c.m[u], cntU(asg, u)) <= sum(cap6(asg, S) for S in c.adm(asg, u)) for u in range(3))
    WL = []; WLi = {}; st = {'r6': 0, 'c8': 0}
    def kadj(asg, x, y):
        if x < 3 and y < 3: return x != y and not any((e0 == (x, y) or e0 == (y, x)) for e0 in F)
        if x < 3: return mem(c.lookup(asg, y - 3), x)
        if y < 3: return mem(c.lookup(asg, x - 3), y)
        return any((e0 == (x - 3, y - 3) or e0 == (y - 3, x - 3)) for e0 in cq)
    def c8find(asg):
        N = 3 + q; A = [[kadj(asg, x, y) for y in range(N)] for x in range(N)]
        for s0 in range(N):
            stk = [(s0, [s0])]
            while stk:
                x, p = stk.pop()
                if len(p) == 8:
                    if A[x][s0]: return p
                    continue
                for y in range(s0 + 1, N):
                    if A[x][y] and y not in p: stk.append((y, p + [y]))
        return None
    def treeX(rest, asg):
        if not rest:
            st['lv'] = st.get('lv', 0) + 1
            if st['lv'] % 20000 == 0: print('progress', v['key'], st, time.time() - T0, flush=True)
            if c.wcheck(asg):
                cyc = c8find(asg)
                if cyc is None:
                    if not r6all(asg):
                        st['r6'] += 1; return ('r6',)
                    raise Exception('R7-OPEN labelling %s in %s' % (asg, v['key']))
                tc = tuple(cyc)
                if tc not in WLi: WLi[tc] = len(WL); WL.append(cyc)
                st['c8'] += 1; return ('c8', WLi[tc])
            r = c.cheap(asg)
            if r is not None: return r
            if wD(asg): return ('fullD',)
            return ('full',)
        if asg:
            r = r2E(asg, len(rest))
            if r is not None: return ('r2E',) + r
        a = rest[0]; ch = []
        for la in range(8):
            if not c.cond(a, la, asg): ch.append(('skip', 'cond')); continue
            na = [(a, la)] + asg
            if capAny(na): ch.append(('skip', 'cap')); continue
            ch.append(treeX(rest[1:], na))
        while ch and ch[-1] == ('skip', 'cond'): ch.pop()   # REVIEW_K4D9_LEAN MINOR-2
        return ('node', ch)
    def leanX(t):
        k = t[0]
        if k in ('r6', 'c8'): raise Exception('r6/c8 in old tree')
        if k == 'skip': return '.skip'
        if k == 'full': return '.full'
        if k == 'fullD': return '.fullD'
        if k == 'cap': return '(.cap %d)' % t[1]
        if k == 'r2': return '(.r2 %d %d %d)' % t[1:]
        if k == 'r2E': return '(.r2E %d %d %d)' % t[1:]
        return '(.node [%s])' % ', '.join(leanX(x) for x in t[1])
    def has(tt, k): return tt[0] == k or (tt[0] == 'node' and any(has(x, k) for x in tt[1]))
    def lean6(tt):   # GX6; tt has no c8
        if tt[0] == 'r6': return '.r6'
        if tt[0] == 'node' and has(tt, 'r6'): return '(.node [%s])' % ', '.join(lean6(x) for x in tt[1])
        return '(.old %s)' % leanX(tt)
    def lean7(tt):   # GX7
        if tt[0] == 'c8': return '(.c8 %d)' % tt[1]
        if tt[0] == 'node' and has(tt, 'c8'): return '(.node [%s])' % ', '.join(lean7(x) for x in tt[1])
        return '(.old %s)' % lean6(tt)
    T0 = time.time()
    t = treeX(ordr, [])
    WIT = [w0 for w0 in witc.values() if w0]
    witK = 'def witK : List (Nat × List Nat × List Nat) := [%s]\n\n' % ', '.join('(%d, %s, %s)' % (w0[0], ln(w0[1]), ln(w0[2])) for w0 in WIT)
    wlK = 'def wlK : List (List Nat) := [%s]\n\n' % ', '.join(ln(x) for x in WL)
    print(v['key'], 'r6 leaves', st['r6'], 'witnesses', len(WIT), 'c8 leaves', st['c8'], 'cycles', len(WL), flush=True)
    def nleaf(tt): return sum(nleaf(x) for x in tt[1]) if tt[0] == 'node' else (0 if tt[0] == 'skip' else 1)
    def ispart(tt): return tt[0] != 'node' or nleaf(tt) <= CUT
    parts = []; partmod = []; groups = [[]]; gl = [0]; combs = [[]]; cimps = [set()]; nth = [0]
    def addpart(asg, d, tt):
        k = nleaf(tt)
        if groups[-1] and gl[0] + k > CUT: groups.append([]); gl[0] = 0
        groups[-1].append(len(parts)); gl[0] += k
        parts.append((asg, d, tt)); partmod.append(len(groups) - 1); return len(parts) - 1
    def need(mod):
        if mod not in cimps[-1] and len(cimps[-1]) >= 90: combs.append([]); cimps.append(set())
        cimps[-1].add(mod)
    def walk(tt, d, asg):
        if ispart(tt):
            i = addpart(asg, d, tt); need('%s.Part%d' % (ns, partmod[i])); return 'part%d' % i
        a = ordr[d]; arms = []
        for la in range(8):
            ch = tt[1][la] if la < len(tt[1]) else ('skip', 'cond')
            if ch[0] == 'skip':
                arms.append('    | %d, _ => Or.inl (by decide +kernel)' % la if ch[1] == 'cond' else '    | %d, _ => Or.inr (Or.inl (by decide +kernel))' % la)
            else: arms.append('    | %d, _ => Or.inr (Or.inr %s)' % (la, walk(ch, d + 1, [(a, la)] + asg)))
        nth[0] += 1; k = nth[0]
        combs[-1].append('theorem r%d : ctxLit.recL7 witK wlK %s %s = false :=\n  recL7_consX ctxLit witK wlK %d %s %s (by decide) (fun la hla => match la, hla with\n%s\n    | _ + 8, h => absurd h (by omega))\n\n'
                         % (k, ln(ordr[d:]), lp(asg), a, ln(ordr[d + 1:]), lp(asg), '\n'.join(arms)))
        return 'r%d' % k
    top = walk(t, 0, [])
    def parttxt(g):
        o = ''
        for i in g:
            (asg, d, tt) = parts[i]
            if has(tt, 'c8'):
                o += 'theorem part%d : ctxLit.recL7 witK wlK %s %s = false :=\n  chkX7_sound ctxLit witK wlK %s %s %s (by decide) (by decide +kernel)\n\n' % (i, ln(ordr[d:]), lp(asg), ln(ordr[d:]), lp(asg), lean7(tt))
            elif has(tt, 'r6'):
                o += 'theorem part%d : ctxLit.recL7 witK wlK %s %s = false :=\n  recL7_false_of_recL6 ctxLit witK wlK _ _ (chkX6_sound ctxLit witK %s %s %s (by decide) (by decide +kernel))\n\n' % (i, ln(ordr[d:]), lp(asg), ln(ordr[d:]), lp(asg), lean6(tt))
            else:
                o += 'theorem part%d : ctxLit.recL7 witK wlK %s %s = false :=\n  recL7_false_of_recL6 ctxLit witK wlK _ _ (recL6_false_of_recL ctxLit witK _ _ (chkX_sound ctxLit %s %s %s (by decide) (by decide +kernel)))\n\n' % (i, ln(ordr[d:]), lp(asg), ln(ordr[d:]), lp(asg), leanX(tt))
        return o
    H7 = HDR.replace('open K4D9C3 K4D9U3', 'open K4D9C3 K4D9U3 K4D9R')
    assert ctxfull.endswith(end)
    wr(ns + '.Ctx', ctxfull[:-len(end)] + witK + wlK + end); order.append(ns + '.Ctx')
    for j, g in enumerate(groups):
        s = H7 % (imp(['%s.Ctx' % ns, 'K4D9U3.CertX', 'K4D9R.R7']), 'CertX+R6+R7 parts %d..%d of %s (%d leaves)' % (g[0], g[-1], v['key'], sum(nleaf(parts[i][2]) for i in g)), ns)
        wr('%s.Part%d' % (ns, j), s + parttxt(g) + end); order.append('%s.Part%d' % (ns, j))
    for j, body in enumerate(combs):
        imps = sorted(cimps[j]) + (['%s.Comb%d' % (ns, j - 1)] if j > 0 else []) + ['%s.Ctx' % ns, 'K4D9U3.CertX', 'K4D9R.R7']
        s = H7 % (imp(imps), 'CertX+R6+R7 combine %d of %s' % (j, v['key']), ns)
        s += ''.join(body)
        if j == len(combs) - 1:
            s += 'theorem closed7 : ctxLit.recL7 witK wlK %s [] = false := %s\n\n' % (ln(ordr), top)
        wr('%s.Comb%d' % (ns, j), s + end); order.append('%s.Comb%d' % (ns, j))
    s = H7.replace('open K4D9C3', 'open SimpleGraph K4D9C3') % (imp(['%s.Comb%d' % (ns, len(combs) - 1), 'K4D9R.R7']), 'R6/R7 final theorem of %s' % v['key'], ns)
    s += ('theorem not_hyp {V : Type*} [Fintype V] [DecidableEq V] {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj]\n'
          '    {uu e : Nat → V} : ¬ Hyp G C uu e %d %s %s %s :=\n  not_hyp_of_rec7 ctxLit %s witK wlK hctx hord closed7\n\n' % (q, lp(cq), lp(F), ln(m), ln(ordr)))
    wr('%s.Final' % ns, s + end); order.append('%s.Final' % ns)
    index[v['key']] = '%s.Final' % ns
    return nleaf(t)
T0 = time.time(); tl = 0
for k in IDXS:
    tl += vec(V[k])
    print('vec', k, 'leaves', tl, 'modules', len(order), 'sec', round(time.time() - T0), flush=True)
tag = '_'.join(map(str, IDXS))
open(os.path.join(HERE, os.environ.get('PFX', 'b1') + '_r6mods_%s.txt' % tag), 'w').write('\n'.join(order) + '\n')
json.dump(index, open(os.path.join(HERE, os.environ.get('PFX', 'b1') + '_r6index_%s.json' % tag), 'w'))
'''
open('emit6_3.py', 'w').write(pre + tail)
