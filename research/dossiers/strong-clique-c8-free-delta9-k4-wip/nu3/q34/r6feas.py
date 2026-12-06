# feasibility: does R6 close the CertX-open labellings of a NU=3 vector? (native, Neon review pending)
import sys, json, itertools
from ctx3 import Ctx, popc, mem, nsub, adjQ, capU
V = json.load(open(sys.argv[1])); k = int(sys.argv[2]); v = V[k]
q = v['q']; cq = [tuple(e) for e in v['cq']]; F = [tuple(e) for e in v['F']]; m = v['m']
c = Ctx(q, cq, F, m); o = c.order()
adj = {a: [b for b in range(q) if adjQ(cq, a, b)] for a in range(q)}
def paths(a, n):  # simple paths from a with n edges
    if n == 0: yield [a]; return
    for p in paths(a, n - 1):
        for b in adj[p[-1]]:
            if b not in p: yield p + [b]
witc = {}
def wit(S):
    if S in witc: return witc[S]
    vs = [x for x in range(q) if mem(S, x)]; res = None
    for n1 in range(5):
        for a in vs:
            for P1 in paths(a, n1):
                if not mem(S, P1[-1]): continue
                for b in vs:
                    if b in P1: continue
                    for P2 in paths(b, 4 - n1):
                        if mem(S, P2[-1]) and not set(P1) & set(P2): res = (S, P1, P2); break
                    if res: break
                if res: break
            if res: break
        if res: break
    witc[S] = res; return res
def cap6(asg, S):
    if wit(S): return 1
    if S == 0: return 1000
    return min([nsub(nsub(9, popc(c.lookup(asg, b))), c.degQ[b]) for b in range(q) if mem(S, b)] or [0])
def cntW(asg, u): return sum(1 for a in range(q) if mem(c.lookup(asg, a), u))
def r6all(asg): return all(nsub(m[u], cntW(asg, u)) <= sum(cap6(asg, S) for S in c.adm(asg, u)) for u in range(3))
opn = []; tot = [0]
def rec(rest, asg):
    if not rest:
        if c.wcheck(asg):
            tot[0] += 1
            if r6all(asg): opn.append(asg)
        return
    a = rest[0]
    for la in range(8):
        if c.cond(a, la, asg): rec(rest[1:], [(a, la)] + asg)
rec(o, [])
print('vector', k, v['key'], 'wcheck-open', tot[0], 'r6-open', len(opn), opn[:3], 'witnesses', sum(1 for x in witc.values() if x))
