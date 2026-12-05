"""Sizing for route (a) usc13: bank11 (non-SC-cut) --attach k<=5--> 12v (e>=29) classes --SC-cut--> viable bank12
--attach k<=5--> 13v (e>=34): must all close. Min-degree pruning ('mindeg': the new vertex is a min-degree vertex) optional.
Streams per-step stats to disk. Native sizing only (no Lean). Usage: size.py MINDEG(0/1)"""
import sys, pickle, itertools, json, time
sys.path.insert(0, '/workspace/research/STRC6/k4d9/neon_scripts/gate0b')
from gate0b import (nat_to_adj, adj_edge_count, find_c8_containing_vertex, IsoCanonBank, generate_sc_cut_cert, adj_to_nat)
from collections import Counter
MD = int(sys.argv[1]); D = 9
out = open('size_md%d.log' % MD, 'w')
def log(*a):
    s = ' '.join(map(str, a)); print(s, flush=True); out.write(s + '\n'); out.flush()
d = pickle.load(open('/workspace/research/STRC6/k4d9/lean_probe/gen0b/b0data.pkl', 'rb'))['data']
reps11 = d['bank11_reps']; c11 = d['close11']
par = [nat_to_adj(11, reps11[i]) for i in range(len(reps11)) if c11[i][0] != 'sc_cut']
log('bank11 parents (non-SC-cut):', len(par), 'e:', dict(Counter(adj_edge_count(a) for a in par)))
def dense7(n, cadj, ep, k):
    if ep + k < 18: return None
    nv = n - 1
    for comb6 in itertools.combinations(range(nv), 6):
        vm = 1 << nv
        for v in comb6: vm |= 1 << v
        if (sum((cadj[v] & vm).bit_count() for v in list(comb6) + [nv])) // 2 >= 18: return list(comb6) + [nv]
    return None
def attach(nprev, parents, emin, kmax):
    nn = nprev + 1; bank = IsoCanonBank(nn); cnt = Counter(); perpar = []
    for pi, padj in enumerate(parents):
        ep = adj_edge_count(padj); m = 0
        for k in range(max(0, emin - ep), kmax + 1):
            for N in itertools.combinations(range(nprev), k):
                m += 1
                cadj = list(padj) + [0]
                for u in N: cadj[u] |= 1 << nprev; cadj[nprev] |= 1 << u
                if any(cadj[u].bit_count() > D for u in N): cnt['deg_gt'] += 1; continue
                e = ep + k
                if 2 * e // nn < k: cnt['avg'] += 1; continue   # new vertex must have degree <= floor(2e/n)
                if MD and any(cadj[u].bit_count() < k for u in range(nprev)): cnt['mindeg'] += 1; continue
                if find_c8_containing_vertex(nn, cadj, nprev) is not None: cnt['c8'] += 1; continue
                if dense7(nn, cadj, ep, k) is not None: cnt['dense7'] += 1; continue
                bank.register_or_match(cadj); cnt['iso'] += 1
        perpar.append(m)
    return bank, cnt, perpar
t = time.time()
b12, cnt12, pp12 = attach(11, par, 29, 5)
log('11->12 attachments:', sum(pp12), dict(cnt12), 'classes12:', len(b12.reps_nat), '%.0fs' % (time.time() - t))
log('classes12 by e:', dict(sorted(Counter(adj_edge_count(a) for a in b12.reps_adj).items())))
via = []; scc = 0
for a in b12.reps_adj:
    if generate_sc_cut_cert(12, a) is not None: scc += 1
    else: via.append(a)
log('12v SC-cut closed:', scc, 'viable:', len(via), 'by e:', dict(sorted(Counter(adj_edge_count(a) for a in via).items())))
pickle.dump({'b12': b12.reps_nat, 'via': [adj_to_nat(a) for a in via]}, open('b12_md%d.pkl' % MD, 'wb'))
t = time.time()
b13, cnt13, pp13 = attach(12, via, 34, 5)
log('12->13 attachments:', sum(pp13), dict(cnt13), 'classes13:', len(b13.reps_nat), '%.0fs' % (time.time() - t))
sv = [a for a in b13.reps_adj if generate_sc_cut_cert(13, a) is None]
log('13v classes by e:', dict(sorted(Counter(adj_edge_count(a) for a in b13.reps_adj).items())), 'non-SC-cut:', len(sv),
    dict(sorted(Counter(adj_edge_count(a) for a in sv).items())))
pickle.dump({'b13': b13.reps_nat, 'sv': [adj_to_nat(a) for a in sv]}, open('b13_md%d.pkl' % MD, 'wb'))
log('DONE')
