# INDEP0AB agg0b.py -- aggregate gate-0B closure data from genl (graphs) + close (per-graph data).
import sys, re, collections
gl = [l.split() for l in open(sys.argv[1]) if int(l.split()[0]) >= int(sys.argv[3])]
cl = [dict(re.findall(r'(\w+)=(\w+)', l)) | {'n': int(l.split()[0]), 'e': int(l.split()[1])} for l in open(sys.argv[2])]
D = int(sys.argv[4]); TGT = 7 * (D - 3) + 1
assert len(gl) == len(cl)
for g, c in zip(gl, cl):
    assert int(g[0]) == c['n'] and int(g[1]) == c['e']
    n = c['n']; ms = [int(x, 16) for x in g[2:2 + n]]
    c['degs'] = sorted((bin(x).count('1') for x in ms), reverse=True); c['masks'] = g[2:2 + n]
    for k in ('conn', 'delta', 'maxdeg', 'c8', 'longcyc', 'sccut', 'qh_adm', 'a', 's9edge', 'asat'): c[k] = int(c[k])
print('any C8 in list:', sum(c['c8'] for c in cl))
for n in sorted({c['n'] for c in cl}):
    L = [c for c in cl if c['n'] == n]
    by = collections.Counter(c['e'] for c in L)
    print('n=%d total=%d by e=%s connected=%d' % (n, len(L), dict(sorted(by.items())), sum(c['conn'] for c in L)))
    for lo in sorted(by):
        S = [c for c in L if c['e'] >= lo]
        print('   e>=%d: all=%d conn=%d  sccut=%d longcyc=%d (either=%d)  not-closed(hereditary)=%d  delta>=4: %d (closed %d)' % (
            lo, len(S), sum(c['conn'] for c in S), sum(c['sccut'] for c in S), sum(c['longcyc'] for c in S),
            sum(1 for c in S if c['sccut'] or c['longcyc']), sum(1 for c in S if not (c['sccut'] or c['longcyc'])),
            sum(1 for c in S if c['delta'] >= 4), sum(1 for c in S if c['delta'] >= 4 and (c['sccut'] or c['longcyc']))))
def bound25(c, a):
    # (2,5): |C| <= max( x0!~x1: 2*min(a,D) + e ; x0~x1 (needs nothing): 1 + 2*min(a,D-1) + e )
    return max(2 * min(a, D) + c['e'], 1 + 2 * min(a, D - 1) + c['e'])
print('--- (2,5) [5]: connected Q with 10 or 11 vertices, e >= %d - 2D = %d' % (TGT, TGT - 2 * D))
open_ = []; stats = collections.Counter()
for c in cl:
    if c['n'] not in (10, 11) or not c['conn'] or c['e'] < TGT - 2 * D: continue
    stats['total'] += 1
    if c['sccut'] or c['longcyc']: stats['sccut/longcyc'] += 1; continue
    b_triv = bound25(c, D)
    if b_triv < TGT: stats['trivial'] += 1; continue
    if not c['qh_adm'] and bound25(c, c['a']) < TGT: stats['QH'] += 1; c['why'] = 'QH'; continue
    if c['s9edge'] and bound25(c, c['asat']) < TGT: stats['Deg9SatEdge'] += 1; c['why'] = 'Deg9'; print('   Deg9-closed: n=%d e=%d degs=%s asat=%d qh_adm=%d a=%d' % (c['n'], c['e'], c['degs'], c['asat'], c['qh_adm'], c['a'])); continue
    open_.append(c)
print('  ', dict(stats), ' OPEN:', len(open_))
for c in open_: print('   OPEN', c['n'], c['e'], c['degs'], c)
# 11v e in {25,26} needing QH (not sccut/longcyc, not Deg9)
need_qh = [c for c in cl if c['n'] == 11 and c['conn'] and c.get('why') == 'QH']
print('  11v closed only via QH (Deg9 not applicable or insufficient):', sum(1 for c in need_qh if not (c['s9edge'] and bound25(c, c['asat']) < TGT)))
nq = [c for c in cl if c['n'] == 11 and c['conn'] and 25 <= c['e'] <= 26 and not (c['sccut'] or c['longcyc']) and (c['qh_adm'] or bound25(c, c['a']) >= TGT)]
print('  11v e in {25,26} surviving SC-cut + QH:', len(nq))
for c in nq: print('     e=%d degs=%s s9edge=%d asat=%d -> Deg9 bound %d' % (c['e'], c['degs'], c['s9edge'], c['asat'], bound25(c, c['asat'])))
