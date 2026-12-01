#!/usr/bin/env python3
"""Independent count/check of deficit-17 positive literal receipt; no Node code reused."""
import collections
import math
import json
import sys
import itertools
import hashlib
from pathlib import Path

def rooted_paths(b):
    path_keys = set()
    exceptional = set()
    pieces = [(0, '')]
    for i in range(1, b):
        pieces = [(0, w+e) for _, w in pieces for e in '+-']
    for _, signs in pieces:
        reversal = signs[::-1].translate(str.maketrans('+-', '-+'))
        for i in range(b):
            key = min((i, signs), (b-1-i, reversal))
            path_keys.add(key)
            if b in (3, 5, 7) and all(x != y for x,y in zip(signs,signs[1:])):
                exceptional.add(key)
    return len(path_keys) - len(exceptional)

def convolve(f, g, M):
    z = [0] * (M+1)
    for i, a in enumerate(f):
        for j, b in enumerate(g[:M+1-i]):
            z[i+j] += a*b
    return z

def rooted(M):
    counts = [0, 1]
    for b in range(2, M+1):
        f = [1]+[0]*(b-1)
        for c in range(1, b):
            g = [0]*b
            for k in range((b-1)//c+1):
                g[k*c] = math.comb(2*counts[c]+k-1,k)
            f = convolve(f,g,b-1)
        counts.append(f[-1])
    return counts

def median_models(h):
    """Completely separate tiny maximum-forward order enumeration."""
    edges=list(itertools.combinations(range(h),2))
    pos={e:i for i,e in enumerate(edges)}
    far=[e for e in edges if e[1]>e[0]+1]
    inversions=[]
    for p in itertools.permutations(range(h)):
        at={v:i for i,v in enumerate(p)}
        inv=sum(1<<pos[u,v] for u,v in edges if at[u]>at[v])
        inversions.append(inv)
    full=(1<<len(edges))-1
    count=0
    for rev in range(1<<len(far)):
        word=sum(1<<pos[e] for k,e in enumerate(far) if (rev>>k)&1)
        forward=full^word
        score=forward.bit_count()
        if all((forward^v).bit_count()<=score for v in inversions):
            count+=1
    return count

def internal():
    R = rooted(8)
    assert R == [0, 1, 2, 7, 26, 107, 458, 2058, 9498]
    f = [1]+[0]*7
    for b in range(3,9):
        good = R[b]-rooted_paths(b)
        g = [0]*8
        for k in range(7//(b-1)+1):
            g[k*(b-1)] = math.comb(good+k-1,k)
        f = convolve(f,g,7)
    return {e:f[e] for e in range(2,8)}

I=internal()
O={2:283664,3:14455,4:1435,5:143,6:15,7:3}
P={e:O[e]*I[e] for e in I}
assert I=={2:4,3:10,4:81,5:402,6:2197,7:11244}
assert sum(P.values())==1519614
width_patterns={h:median_models(h) for h in range(3,7)}
assert width_patterns=={3:2,4:4,5:17,6:108}
print('Exact independent inward', I, 'joined', P, 'patterns',width_patterns)
if len(sys.argv)==2:
    body=Path(sys.argv[1]).read_bytes()
    assert hashlib.sha256(body).hexdigest() == 'f8a96d696bcc92fdf4238c390001a73f0a95f457898208272462eeccce106fd9'
    raw=collections.Counter(); words=collections.Counter(); width=collections.Counter()
    unique=set(); digest=set(); leftover=[]; comparisons=0
    for line in body.decode('utf-8').splitlines():
        if not line.startswith('{"shard":'):
            continue
        x=json.loads(line); ident=x['shard']; d=x['inputSHA256']
        assert ident not in unique and d not in digest, (ident,d)
        unique.add(ident); digest.add(d)
        assert sum(int(v) for v in x['raw'].values()) and 0<x['total']<=24000
        assert sum(x['stats'][e]['count'] for e in x['raw'])==x['total']
        assert sum(x['stats'][e]['checked'] for e in x['raw'])==x['comparisons']
        assert sum(x['stats'][e]['unclosed'] for e in x['raw'])==len(x['unclosed'])
        comparisons+=x['comparisons'];leftover.extend(x['unclosed'])
        assert {int(k):v for k,v in x['inward'].items()}==I
        for es,n in x['raw'].items():
            e=int(es); raw[e]+=n; row=x['stats'][es]
            assert row['count']==n*I[e]
            assert sum(row['widths'].values())+row['unclosed']==row['count']
            assert sum(width_patterns[int(h)]*n for h,n in row['widths'].items())==row['checked']
            words[e]+=row['count'];width.update({int(k):v for k,v in row['widths'].items()})
    assert unique==set(range(64)) and raw==O and words==P
    assert len(leftover)==len(set(leftover))
    assert dict(width)=={3:1401649,4:116027,5:1937,6:1} and comparisons==3300443 and not leftover
    print('Independent raw/accepted ledger PASS',len(unique),'shards;',comparisons,'comparisons;', dict(width), len(leftover),'open')

from itertools import product

N=0
for h,e,k in product(range(3,6),range(2,8),range(1,6)):
 for q in range(1,e//2+1):
  # A p branch of size a consumes a-1, and the q−1 others at least 2 each.
  a=e+1-2*(q-1)
  m=17-q-h
  assert m>=k
  for b in range(1,a+1):
   assert 2*max(b-2,0) <= 2*(m-k), ('p',h,e,k,q,b)
   N+=1
  for s in range(1,h):
   for extra in range(h-s):
    m=17-q-h+s+extra
    for b in range(1,a-s+1):
     assert 2*max(b-2,0)+h-1 <= 2*(m-k), ('inside-in',h,e,k,q,s,extra,b)
     N+=1
    # Residual forbids t−b≤4; the reserve is independently a singleton.
    t=15-e
    for b in range(1,min(t-s,t-5)+1):
     imb=1 if s==1 and extra==0 else h-1
     assert 2*max(b-2,0)+imb <= 2*(m-k), ('inside-out',h,e,k,q,s,extra,b)
     N+=1
print('DEFICIT17-EXACT-DOWNSHIFT-OFFSET-ARITHMETIC-PASS',N)
