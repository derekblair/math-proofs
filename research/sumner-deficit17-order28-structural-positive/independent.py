#!/usr/bin/env python3
"""Independent ledger and local orientation census of the two missing predecessor rows."""
from itertools import combinations, permutations, product
from math import comb
from collections import Counter
import json
import sys

# Rooted oriented path count by orbit of reflection; alternating paths
# at odd orders 3,5 have n+1 rooted exceptions and are never selected here.
def path_count(b):
    return (b*2**(b-1)+(2**((b-1)//2) if b%2 else 0))//2
u4=path_count(4); u5=path_count(5)-6
assert (u4,u5)==(16,36)
anti3=4
inner={3:u4,4:u5,5:u4*anti3,
       6:comb(u4+1,2)+u4*(26-u4)+u5*anti3,
       7:26*107-(26-u4)*(107-u5)+u4*comb(anti3+1,2)}
O={3:14455,4:1435,5:143,6:15,7:3}
J={e:inner[e]*O[e] for e in inner}
assert inner=={3:16,4:36,5:64,6:440,7:2232} and sum(J.values())==305388

def median_models(h):
    E=list(combinations(range(h),2)); loc={e:i for i,e in enumerate(E)}
    far=[e for e in E if e[1]-e[0]>1]
    reversals=[]
    for p in permutations(range(h)):
        at={v:i for i,v in enumerate(p)}
        reversals.append(sum(1<<loc[x,y] for x,y in E if at[x]>at[y]))
    full=(1<<len(E))-1; count=0
    for bits in range(1<<len(far)):
        rv=sum(1<<loc[e] for i,e in enumerate(far) if (bits>>i)&1)
        w=full^rv; old=w.bit_count()
        if all((w^q).bit_count()<=old for q in reversals):count+=1
    return count
M={h:median_models(h) for h in range(3,7)}
assert M=={3:2,4:4,5:17,6:108}
print('Independent inward choices',inner,'signed joins',J,'pattern counts',M)
if len(sys.argv)==2:
    q=Counter(); words=Counter(); widths=Counter(); checks=Counter()
    used=set(); hashes=set(); outstanding=[]
    for line in open(sys.argv[1]):
        if not line.startswith('{"batch":'):continue
        row=json.loads(line); b=row['batch']
        assert b not in used and row['inputSHA'] not in hashes
        used.add(b); hashes.add(row['inputSHA'])
        assert 0<row['total']<=20000
        assert {int(k):v for k,v in row['inward'].items()}==inner
        assert sum(x['count'] for x in row['stats'].values())==row['total']
        assert sum(x['checked'] for x in row['stats'].values())==row['comparisons']
        assert sum(x['unclosed'] for x in row['stats'].values())==len(row['unclosed'])
        outstanding.extend(row['unclosed'])
        for key,v in row['raw'].items():
            e=int(key); q[e]+=v; x=row['stats'][key]
            assert x['count']==v*inner[e]
            assert sum(x['widths'].values())+x['unclosed']==x['count']
            assert sum(M[int(h)]*w for h,w in x['widths'].items())==x['checked']
            words[e]+=x['count'];checks[e]+=x['checked']
            widths.update({int(h):w for h,w in x['widths'].items()})
    assert used==set(range(16)) and q==O and words==J
    assert len(outstanding)==len(set(outstanding))
    assert sum(widths.values())+len(outstanding)==305388
    print('Independent 16-batch ledger PASS',dict(widths),dict(checks),sum(checks.values()),'comparisons;',len(outstanding),'open')
