#!/usr/bin/env python3
"""Generate the finite sparse branch's exact directed certificate.

Build from this directory:
    g++ -O3 -std=c++20 finite-grouped-cover.cpp -lgmpxx -lgmp -o /tmp/finite-grouped-cover
    python3 replay-finite-grouped.py /tmp/finite-grouped-cover > finite-cover.tsv
The generator does not build or execute Lean.
"""
from pathlib import Path
from runpy import run_path
from subprocess import Popen, PIPE
from sys import argv

reference = run_path(str(Path(__file__).with_name("replay-finite-secant.py")))
limit = 5599
p = Popen([argv[1]], stdin=PIPE, stdout=PIPE, text=True, bufsize=1)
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
L = 1
count = 0
while L <= limit:
    N = min(limit, L + (0 if L == 12 else L//12))
    def mode(k):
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
        tag, l, n, start, finish, gap = line.split()
        l, n, start, finish, gap = map(int, (l, n, start, finish, gap))
        assert tag == "LEAF" and (l,n,start) == (L,N,left) and start < finish and gap >= 0
        print(l, n, start, finish, gap, sep="\t")
        left = finish
        count += 1
    assert left == min(N*512, 800*1024, 400*1024+(640000*1024+L-1)//L)
    L = N+1
tag, slabs, leaves, depth, failures, minimum_floor = p.stdout.readline().split()
assert p.wait() == 0 and tag == "DONE"
assert (int(slabs), int(leaves), int(depth), int(failures)) == (83, count, 14, 0)
assert count == 27960
