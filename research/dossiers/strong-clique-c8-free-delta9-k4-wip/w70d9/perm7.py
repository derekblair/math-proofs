#!/usr/bin/env python3
"""perm7.py — reorder L7 so classes referenced by witness-heavy L6 parents get small indices (kernel getD cost of
.cls witnesses; S7 over-cap fix). Rewrites cls7.json (from cls7_orig.json) and trees70p.jsonl (native)."""
import json
D = json.load(open('cls7_orig.json')); W = D['W']['7']; n = len(D['L']['7'])
sc = [0] * n
for Wc in W:
    for w in Wc: sc[w[1]] += len(Wc) ** 2
order = sorted(range(n), key=lambda j: (-sc[j], j)); pi = [0] * n
for i, j in enumerate(order): pi[j] = i
D['L']['7'] = [D['L']['7'][order[i]] for i in range(n)]
D['W']['7'] = [[[N, pi[j], s] for N, j, s in Wc] for Wc in W]
json.dump(D, open('cls7.json', 'w'))
T = {}
for l in open('trees70b_orig.jsonl'):
    j, t = json.loads(l); T[j] = t
with open('trees70p.jsonl', 'w') as f:
    for i in range(n): f.write(json.dumps([i, T[order[i]]]) + '\n')
print('permuted', n)
