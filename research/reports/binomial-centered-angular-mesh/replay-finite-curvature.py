#!/usr/bin/env python3
"""Rebuild the mixed curvature/clamp 76-slab certificate with exact integer arithmetic.

    g++ -O3 -std=c++20 finite-curvature-cover.cpp -lgmpxx -lgmp -o /tmp/finite-sharp-cover
    python3 replay-finite-sharp.py /tmp/finite-sharp-cover 128 12 6 > finite-sharp.tsv
The three tuning arguments are mass-switch cutoff, low and high slab divisors.
This generator does not execute Lean.
"""
from pathlib import Path
from math import isqrt
from runpy import run_path
from subprocess import Popen, PIPE
from sys import argv

reference = run_path(str(Path(__file__).with_name("replay-finite-secant.py")))
limit = 5599
p = Popen(list(argv[1:2]+argv[3:5]), stdin=PIPE, stdout=PIPE, text=True, bufsize=1)
def send(nums):
    p.stdin.write(" ".join(map(str, nums)) + "\n")
send(reference["targets"]())
exps = reference["exptable"]()
send(exps)
logs = [(0, 0)] + [reference["logpair"](j, 1) for j in range(1, limit+1)]
lo = [0]
hi = [0]
for a, b in logs[1:]:
    lo.append(lo[-1] + a)
    hi.append(hi[-1] + b)
baseline=run_path(str(Path(__file__).with_name("replay-poisson-secant.py")))
poisson=baseline['make_modes'](exps)[1]
def ceildiv(a,b):
    return (a+b-1)//b
def fast_mass(L,k):
    if not 0<k<L:return 1<<40
    j=min(k,L-k)
    m=poisson[j] if j<8 else ceildiv((1<<40)*10**9,isqrt(2*j*3141592653*10**9))
    return ceildiv(m*10**9,isqrt(((L-j)*10**18)//L))
L = 1
count = 0
while L <= limit:
    N = min(limit, L + (0 if L == 12 else L//int(argv[3 if L<=1620 else 4])))
    def mode(k):
        if L>=int(argv[2]): return fast_mass(L,k)
        if k == 0 or L <= k:
            return 1 << 40
        ell = L-k
        u = hi[L] - lo[k] - lo[ell] + k*logs[k][1] + ell*logs[ell][1] - L*logs[L][0]
        return 1 << 40 if u >= 0 else exps[min(32768, (-u)>>30)]
    send(mode(k) for k in range(min(N, 1599)+1))
    p.stdin.flush()
    left = 0
    for line in p.stdout:
        if line.strip() == "END":
            break
        tag, l, n, start, finish, gap, method = line.split()
        l, n, start, finish, gap = map(int, (l, n, start, finish, gap))
        assert tag == "LEAF" and (l,n,start) == (L,N,left) and start < finish and gap >= 0
        assert method in ("0", "1") and (method=="0" or start>0)
        print(l, n, start, finish, gap, method, sep="\t")
        left = finish
        count += 1
    assert left == min(N*512, 800*1024, 800*1024 if L<1600 else 512*L-isqrt(262144*L*(L-1600)))
    L = N+1
tag, slabs, leaves, depth, failures, minimum_floor = p.stdout.readline().split()
assert p.wait() == 0 and tag == "DONE"
assert int(leaves)==count and not int(failures)
print("checked",slabs,count,depth,minimum_floor)
